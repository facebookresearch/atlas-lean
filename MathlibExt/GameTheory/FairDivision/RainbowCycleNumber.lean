/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rainbow cycle number

The rainbow cycle number `R(d)` (`rainbowCycleNumber`, with `RainbowCycleNumber.HasRainbowCycle`
and `RainbowCycleNumber.AdmissiblePartCount`) is the largest number of nonempty parts of at most `d`
vertices each in a partite digraph in which every vertex has an incoming neighbour in each other
part and no directed cycle has its vertices in pairwise distinct parts. It satisfies
`d ≤ R(d) ≤ d ^ 4 + d`, and `R(d) ≤ (1 + o(1)) d log d`.

## Main results

* `rainbowCycleNumber`: the rainbow cycle number, whose existence is the bound
  `R(d) ≤ d ^ 4 + d`.
* `rainbowCycleNumber_bounds`: the theorem.

## Implementation notes

* **`R(d) ≤ d ^ 4 + d`** (`RainbowCycleNumber.hasRainbowCycle_of_lt`), after Chaudhury, Garg,
  Mehlhorn, Mehta and Misra. With more than `d ^ 4 + d` parts, call the parts `0, …, d - 1` base
  parts. A pattern is an ordered pair of vertices of base parts, so there are at most `d ^ 4`
  patterns, fewer than the other parts; a part *realizes* the pattern `(x, y)` when some vertex `z`
  of it has arcs `x → z → y`. A greedy choice (`RainbowCycleNumber.exists_bypass`) gives a non-base
  part `ℓ₀` and, injectively, a non-base bypass part other than `ℓ₀` for every pattern `ℓ₀`
  realizes. Tracing backwards from a vertex of `ℓ₀`, through the base parts `d - 1, …, 0`
  alternately with part `ℓ₀`, two of the `d + 1` visits to `ℓ₀` coincide; the closed walk between
  them visits distinct base parts, and rerouting each of its passages through `ℓ₀` through the
  bypass part of its pattern gives a rainbow cycle. The source chooses the bypass parts through
  representative sets of Boolean vectors, disjoint for distinct pairs of base parts.
* **`R(d) ≥ d`** (`RainbowCycleNumber.admissiblePartCount_self`): the source's digraph on the
  parts `Fin d` with `d` levels each, arcs `(i, ℓ) → (j, ℓ)` and `(j, ℓ) → (i, ℓ + 1)` for `i < j`,
  levels modulo `d`. Around a rainbow cycle the levels rise by the number of descents, which is
  between `1` and `d - 1`, so they cannot return modulo `d`.
* **`R(d) ≤ (1 + o(1)) d log d`** (`RainbowCycleNumber.exists_le_mul_log`), after Akrami, Alon,
  Chaudhury, Garg, Mehlhorn and Mehta: if `k (1 - 1/d) ^ (k - 1) < 1`, some choice of one vertex in
  each part gives every chosen vertex a chosen incoming neighbour
  (`RainbowCycleNumber.hasRainbowCycle_of_mul_pow_lt`), as the choices that fail at a part number at
  most `k (1 - 1/d) ^ (k - 1)` times all choices; this counting replaces the source's probability.
  Walking backwards along chosen incoming neighbours then closes a cycle through distinct parts
  (`RainbowCycleNumber.hasRainbowCycle_of_selection`). The asymptotic form uses
  `k (1 - 1/d) ^ (k - 1) ≤ k exp (-(k - 1)/d)`, which decreases in `k ≥ d`
  (`RainbowCycleNumber.mul_exp_le_mul_exp`), and `log d = o(d ^ ε)`.

Public helpers: `RainbowCycleNumber.HasRainbowCycle` and `RainbowCycleNumber.AdmissiblePartCount`,
and the lemmas named above, with
`RainbowCycleNumber.hasRainbowCycle_of_seq`, `RainbowCycleNumber.le_of_admissiblePartCount`,
`RainbowCycleNumber.admissiblePartCount_one` and
`RainbowCycleNumber.one_le_mul_pow_of_admissiblePartCount`.

## References

* B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta and P. Misra, *Improving envy freeness up to any
  good guarantees through rainbow cycle number*, Mathematics of Operations Research 49(4) (2024),
  2323–2340 (EC 2021: *Improving EFX guarantees through rainbow cycle number*); numbering of
  arXiv:2103.01628v1 (the version read).
* H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn and R. Mehta, *EFX: a simpler approach
  and an (almost) optimal guarantee via rainbow cycle number*, EC 2023; Operations Research 73(2)
  (2025), 738–751; numbering of arXiv:2205.07638v2 (the version read, titled *EFX allocations:
  simplifications and improvements*).
-/

namespace MetaMathlibExt

@[expose] public section

namespace RainbowCycleNumber

/-- A positive-length directed cycle whose vertices have distinct part labels.
Addition in `Fin (m + 1)` includes the closing arc and allows cycles of length two. -/
def HasRainbowCycle {n k : ℕ} (G : Digraph (Fin n)) (part : Fin n → Fin k) : Prop :=
  ∃ (m : ℕ) (cycle : Fin (m + 1) → Fin n),
    Function.Injective (part ∘ cycle) ∧ ∀ i, G.Adj (cycle i) (cycle (i + 1))

/-- `AdmissiblePartCount d k` means that there is a digraph on finitely many vertices, with its
vertices split into `k` nonempty parts of at most `d` vertices each and arcs only between different
parts, in which every vertex has an incoming neighbor in each other part and no directed cycle of
positive length has its vertices in pairwise distinct parts (no rainbow cycle). -/
def AdmissiblePartCount (d k : ℕ) : Prop :=
  ∃ (n : ℕ) (G : Digraph (Fin n)) (part : Fin n → Fin k),
    Function.Surjective part ∧
    (∀ i, (Finset.univ.filter fun v => part v = i).card ≤ d) ∧
    (∀ u v, G.Adj u v → part u ≠ part v) ∧
    (∀ v j, j ≠ part v → ∃ u, part u = j ∧ G.Adj u v) ∧
    ¬ HasRainbowCycle G part


variable {n k d : ℕ} {G : Digraph (Fin n)} {part : Fin n → Fin k}

-- A cyclic sequence of `L ≥ 1` vertices, with an arc from each to the next and from the last back
-- to the first, whose parts are pairwise distinct, is a rainbow cycle.
theorem hasRainbowCycle_of_seq (c : ℕ → Fin n) (L : ℕ) (hL : 0 < L)
    (hadj : ∀ i, i + 1 < L → G.Adj (c i) (c (i + 1))) (hclose : G.Adj (c (L - 1)) (c 0))
    (hinj : ∀ i j, i < L → j < L → part (c i) = part (c j) → i = j) :
    HasRainbowCycle G part := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  refine ⟨m, fun i => c i.val, fun i j h => Fin.ext (hinj _ _ i.isLt j.isLt h), fun i => ?_⟩
  have h := Fin.val_add_one i
  split_ifs at h with hi
  · have hv : i.val = m := by rw [hi]; rfl
    simp only [h, hv]
    simpa using hclose
  · have hlt : i.val < m := by
      have := i.isLt
      have : i.val ≠ m := fun h' => hi (Fin.ext (by simpa using h'))
      omega
    simp only [h]
    exact hadj _ (by omega)

-- Greedy choice of distinct bypasses: when a finite set `P` of patterns is smaller than a finite
-- set `L` of parts, some part `l₀ ∈ L` is such that every pattern it realizes (`R p l₀`) can be
-- given, injectively, a part of `L` other than `l₀` that realizes it.
theorem exists_bypass {α β : Type*} (R : α → β → Prop)
    (P : Finset α) (L : Finset β) (h : P.card < L.card) :
    ∃ l₀ ∈ L, ∃ ρ : α → β, (∀ p ∈ P, R p l₀ → ρ p ∈ L ∧ ρ p ≠ l₀ ∧ R p (ρ p)) ∧
      ∀ p ∈ P, ∀ q ∈ P, R p l₀ → R q l₀ → ρ p = ρ q → p = q := by
  classical
  induction P using Finset.induction_on generalizing L with
  | empty =>
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.1 (by simpa using h)
    exact ⟨l₀, hl₀, fun _ => l₀, by simp, by simp⟩
  | insert a P ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    by_cases hR : ∃ l ∈ L, R a l
    · obtain ⟨l, hl, hal⟩ := hR
      obtain ⟨l₀, hl₀, ρ, hρ, hinj⟩ :=
        ih (L.erase l) (by rw [Finset.card_erase_of_mem hl]; omega)
      obtain ⟨hl₀l, hl₀L⟩ := Finset.mem_erase.1 hl₀
      refine ⟨l₀, hl₀L, fun p => if p = a then l else ρ p, fun p hp hpl => ?_,
        fun p hp q hq hpl hql hpq => ?_⟩
      · by_cases hpa : p = a
        · subst hpa
          simp only [↓reduceIte]
          exact ⟨hl, fun h => hl₀l h.symm, hal⟩
        · simp only [hpa, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := hρ p ((Finset.mem_insert.1 hp).resolve_left hpa) hpl
          exact ⟨(Finset.mem_erase.1 h1).2, h2, h3⟩
      · by_cases hpa : p = a <;> by_cases hqa : q = a
        · rw [hpa, hqa]
        · simp only [hpa, hqa, ↓reduceIte] at hpq
          exact absurd hpq.symm
            (Finset.mem_erase.1 (hρ q ((Finset.mem_insert.1 hq).resolve_left hqa) hql).1).1
        · simp only [hpa, hqa, ↓reduceIte] at hpq
          exact absurd hpq
            (Finset.mem_erase.1 (hρ p ((Finset.mem_insert.1 hp).resolve_left hpa) hpl).1).1
        · simp only [hpa, hqa, ↓reduceIte] at hpq
          exact hinj p ((Finset.mem_insert.1 hp).resolve_left hpa) q
            ((Finset.mem_insert.1 hq).resolve_left hqa) hpl hql hpq
    · push Not at hR
      obtain ⟨l₀, hl₀, ρ, hρ, hinj⟩ := ih L (by omega)
      have hmem : ∀ p ∈ insert a P, R p l₀ → p ∈ P := fun p hp hpl =>
        (Finset.mem_insert.1 hp).resolve_left fun h => hR l₀ hl₀ (h ▸ hpl)
      exact ⟨l₀, hl₀, ρ, fun p hp hpl => hρ p (hmem p hp hpl) hpl,
        fun p hp q hq hpl hql => hinj p (hmem p hp hpl) q (hmem q hq hql) hpl hql⟩

-- With more than `d ^ 4 + d` nonempty parts of at most `d` vertices each, and an incoming
-- neighbour of every vertex in each other part, there is a rainbow cycle.
theorem hasRainbowCycle_of_lt (hsurj : Function.Surjective part)
    (hcard : ∀ i, (Finset.univ.filter fun v => part v = i).card ≤ d)
    (hin : ∀ v j, j ≠ part v → ∃ u, part u = j ∧ G.Adj u v) (hk : d ^ 4 + d < k) :
    HasRainbowCycle G part := by
  classical
  have hk0 : 0 < k := by omega
  have hd : 1 ≤ d := by
    obtain ⟨v, hv⟩ := hsurj ⟨0, hk0⟩
    have h1 := hcard ⟨0, hk0⟩
    have h2 : 0 < (Finset.univ.filter fun w => part w = ⟨0, hk0⟩).card :=
      Finset.card_pos.2 ⟨v, by simp [hv]⟩
    omega
  -- the parts `0, …, d - 1` are the base parts; `L` holds the others
  set L : Finset (Fin k) := Finset.univ.filter fun i => d ≤ i.val with hLdef
  have hL : k - d ≤ L.card := by
    have : (Finset.univ.filter fun i : Fin k => i.val < d).card ≤ d := by
      calc (Finset.univ.filter fun i : Fin k => i.val < d).card
          ≤ (Finset.range d).card := Finset.card_le_card_of_injOn (fun i => i.val)
            (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)
            (fun i _ j _ h => Fin.ext h)
        _ = d := Finset.card_range d
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun i : Fin k => i.val < d)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hsplit
    rw [hLdef]
    omega
  -- the vertices of the base parts
  set BV : Finset (Fin n) := Finset.univ.filter fun v => (part v).val < d with hBVdef
  have hBV : BV.card ≤ d * d := by
    have hsub : BV ⊆ (Finset.range d).biUnion fun i =>
        if h : i < k then Finset.univ.filter fun v => part v = ⟨i, h⟩ else ∅ := by
      intro v hv
      have hlt : (part v).val < d := (Finset.mem_filter.1 hv).2
      refine Finset.mem_biUnion.2 ⟨(part v).val, Finset.mem_range.2 hlt, ?_⟩
      simp [(part v).isLt]
    calc BV.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range d).card * d := Finset.card_biUnion_le_card_mul _ _ _ fun i _ => by
          split_ifs with h
          · exact hcard _
          · simp
      _ = d * d := by rw [Finset.card_range]
  set P : Finset (Fin n × Fin n) := BV ×ˢ BV with hPdef
  have hP : P.card < L.card := by
    have : P.card ≤ d ^ 4 := by
      rw [hPdef, Finset.card_product]
      calc BV.card * BV.card ≤ (d * d) * (d * d) := Nat.mul_le_mul hBV hBV
        _ = d ^ 4 := by ring
    omega
  let R : Fin n × Fin n → Fin k → Prop := fun p ℓ => ∃ z, part z = ℓ ∧ G.Adj p.1 z ∧ G.Adj z p.2
  obtain ⟨ℓ₀, hℓ₀, ρ, hρ, hρinj⟩ := exists_bypass R P L hP
  have hℓ₀d : d ≤ ℓ₀.val := (Finset.mem_filter.1 hℓ₀).2
  -- the backward trace
  have hin' : ∀ v j, ∃ u, j ≠ part v → part u = j ∧ G.Adj u v := by
    intro v j
    by_cases h : j ≠ part v
    · obtain ⟨u, hu⟩ := hin v j h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose f hf using hin'
  let b : ℕ → Fin k := fun s => ⟨d - 1 - s, by omega⟩
  have hb : ∀ s, (b s).val = d - 1 - s := fun s => rfl
  have hbℓ : ∀ s, b s ≠ ℓ₀ := fun s h => by
    have := hb s
    rw [h] at this
    omega
  obtain ⟨w₀, hw₀⟩ := hsurj ℓ₀
  let W : ℕ → Fin n := fun s => Nat.rec w₀ (fun s w => f (f w (b s)) ℓ₀) s
  let V : ℕ → Fin n := fun s => f (W s) (b s)
  have hWs : ∀ s, W (s + 1) = f (V s) ℓ₀ := fun s => rfl
  have hWpart : ∀ s, part (W s) = ℓ₀ := by
    intro s
    induction s with
    | zero => exact hw₀
    | succ s ih =>
      have hV := hf (W s) (b s) (by rw [ih]; exact hbℓ s)
      rw [hWs]
      exact (hf (V s) ℓ₀ (by rw [hV.1]; exact (hbℓ s).symm)).1
  have hV : ∀ s, part (V s) = b s ∧ G.Adj (V s) (W s) := fun s =>
    hf (W s) (b s) (by rw [hWpart s]; exact hbℓ s)
  have hWV : ∀ s, G.Adj (W (s + 1)) (V s) := fun s => by
    rw [hWs]
    exact (hf (V s) ℓ₀ (by rw [(hV s).1]; exact (hbℓ s).symm)).2
  -- two of `W 0, …, W d` coincide, as part `ℓ₀` has at most `d` vertices
  obtain ⟨x, hx, y, hy, hxy, hWxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (d + 1)) (t := Finset.univ.filter fun v => part v = ℓ₀)
    (by simpa using Nat.lt_succ_of_le (hcard ℓ₀)) (f := W)
    (fun s _ => by simpa using hWpart s)
  obtain ⟨s₁, s₂, hs, hs₂, hW12⟩ : ∃ s₁ s₂, s₁ < s₂ ∧ s₂ ≤ d ∧ W s₁ = W s₂ := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, by simpa [Nat.lt_succ_iff] using hy, hWxy⟩
    · exact ⟨y, x, h, by simpa [Nat.lt_succ_iff] using hx, hWxy.symm⟩
  set t := s₂ - s₁ with htdef
  have ht : 0 < t := by omega
  -- the cycle through the base parts, and its patterns
  let X : ℕ → Fin n := fun r => V (s₂ - 1 - r)
  have hXpart : ∀ r, r < t → (part (X r)).val = d - 1 - (s₂ - 1 - r) := fun r _ => by
    simp only [X, (hV _).1, hb]
  have hXBV : ∀ r, r < t → X r ∈ BV := fun r hr => by
    simp only [hBVdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hXpart r hr]
    omega
  let p : ℕ → Fin n × Fin n := fun r => (X r, X ((r + 1) % t))
  have hpP : ∀ r, r < t → p r ∈ P := fun r hr =>
    Finset.mem_product.2 ⟨hXBV r hr, hXBV _ (Nat.mod_lt _ ht)⟩
  have hpR : ∀ r, r < t → R (p r) ℓ₀ := by
    intro r hr
    refine ⟨W (s₂ - 1 - r), hWpart _, (hV _).2, ?_⟩
    change G.Adj (W (s₂ - 1 - r)) (X ((r + 1) % t))
    rcases Nat.lt_or_ge (r + 1) t with h | h
    · rw [Nat.mod_eq_of_lt h]
      have : s₂ - 1 - r = (s₂ - 1 - (r + 1)) + 1 := by omega
      rw [this]
      exact hWV _
    · have h1 : r + 1 = t := by omega
      rw [h1, Nat.mod_self]
      have h2 : s₂ - 1 - r = s₁ := by omega
      have h3 : s₂ = (s₂ - 1 - 0) + 1 := by omega
      rw [h2, hW12, h3]
      exact hWV _
  -- the bypasses
  have hZ : ∀ r, ∃ z, r < t → part z = ρ (p r) ∧ G.Adj (X r) z ∧ G.Adj z (X ((r + 1) % t)) := by
    intro r
    by_cases hr : r < t
    · obtain ⟨z, hz⟩ := (hρ (p r) (hpP r hr) (hpR r hr)).2.2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨w₀, fun h => absurd h hr⟩
  choose Z hZ using hZ
  have hρL : ∀ r, r < t → d ≤ (ρ (p r)).val := fun r hr =>
    (Finset.mem_filter.1 (hρ (p r) (hpP r hr) (hpR r hr)).1).2
  have hXinj : ∀ r r', r < t → r' < t → X r = X r' → r = r' := by
    intro r r' hr hr' h
    have h1 := hXpart r hr
    have h2 := hXpart r' hr'
    rw [h] at h1
    omega
  -- the rainbow cycle
  let c : ℕ → Fin n := fun i => if i % 2 = 0 then X (i / 2) else Z (i / 2)
  refine hasRainbowCycle_of_seq (part := part) c (2 * t) (by omega) (fun i hi => ?_) ?_
    (fun i j hi hj hij => ?_)
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hc1 : c i = X (i / 2) := by simp [c, h]
      have hc2 : c (i + 1) = Z (i / 2) := by
        have : (i + 1) % 2 = 1 := by omega
        have h' : (i + 1) / 2 = i / 2 := by omega
        simp [c, this, h']
      rw [hc1, hc2]
      exact (hZ (i / 2) (by omega)).2.1
    · have hc1 : c i = Z (i / 2) := by simp [c, h]
      have hc2 : c (i + 1) = X (i / 2 + 1) := by
        have : (i + 1) % 2 = 0 := by omega
        have h' : (i + 1) / 2 = i / 2 + 1 := by omega
        simp [c, this, h']
      rw [hc1, hc2]
      have := (hZ (i / 2) (by omega)).2.2
      rwa [Nat.mod_eq_of_lt (by omega)] at this
  · have hc1 : c (2 * t - 1) = Z (t - 1) := by
      have : (2 * t - 1) % 2 = 1 := by omega
      have h' : (2 * t - 1) / 2 = t - 1 := by omega
      simp [c, this, h']
    have hc2 : c 0 = X 0 := by simp [c]
    rw [hc1, hc2]
    have := (hZ (t - 1) (by omega)).2.2
    rwa [show t - 1 + 1 = t by omega, Nat.mod_self] at this
  · have hcX : ∀ i, i % 2 = 0 → c i = X (i / 2) := fun i h => by simp [c, h]
    have hcZ : ∀ i, i % 2 = 1 → c i = Z (i / 2) := fun i h => by simp [c, h]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
    · rw [hcX i hi2, hcX j hj2] at hij
      have h1 := hXpart (i / 2) (by omega)
      have h2 := hXpart (j / 2) (by omega)
      rw [hij] at h1
      omega
    · rw [hcX i hi2, hcZ j hj2, (hZ (j / 2) (by omega)).1] at hij
      have h1 := hXpart (i / 2) (by omega)
      have h2 := hρL (j / 2) (by omega)
      rw [hij] at h1
      omega
    · rw [hcZ i hi2, hcX j hj2, (hZ (i / 2) (by omega)).1] at hij
      have h1 := hXpart (j / 2) (by omega)
      have h2 := hρL (i / 2) (by omega)
      rw [← hij] at h1
      omega
    · rw [hcZ i hi2, hcZ j hj2, (hZ (i / 2) (by omega)).1, (hZ (j / 2) (by omega)).1] at hij
      have := hρinj (p (i / 2)) (hpP _ (by omega)) (p (j / 2)) (hpP _ (by omega))
        (hpR _ (by omega)) (hpR _ (by omega)) hij
      have h := hXinj (i / 2) (j / 2) (by omega) (by omega) (congrArg Prod.fst this)
      omega

-- An admissible number of parts is at most `d ^ 4 + d`.
theorem le_of_admissiblePartCount (h : AdmissiblePartCount d k) : k ≤ d ^ 4 + d := by
  obtain ⟨n, G, part, hsurj, hcard, -, hin, hno⟩ := h
  by_contra hlt
  exact hno (hasRainbowCycle_of_lt hsurj hcard hin (by omega))

-- One part with one vertex and no arcs is admissible.
theorem admissiblePartCount_one (hd : 1 ≤ d) : AdmissiblePartCount d 1 := by
  refine ⟨1, ⊥, fun _ => 0, fun i => ⟨0, Subsingleton.elim _ _⟩, fun i => ?_,
    fun u v h => absurd h (by simp), fun v j hj => absurd (Subsingleton.elim j _) hj, ?_⟩
  · calc (Finset.univ.filter fun v : Fin 1 => (0 : Fin 1) = i).card
        ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
      _ ≤ d := by simpa using hd
  · rintro ⟨m, c, -, hadj⟩
    simpa using hadj 0

-- The parts `Fin d` of `d` levels each, with arcs `(i, ℓ) → (j, ℓ)` and `(j, ℓ) → (i, ℓ + 1)`
-- for `i < j`, levels taken modulo `d`, form an admissible digraph with `d` parts.
theorem admissiblePartCount_self (hd : 1 ≤ d) : AdmissiblePartCount d d := by
  classical
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let part : Fin (d * d) → Fin d := fun v => (e.symm v).1
  let lev : Fin (d * d) → ℕ := fun v => (e.symm v).2.val
  let G : Digraph (Fin (d * d)) :=
    { Adj := fun u v => (part u < part v ∧ lev v = lev u) ∨
        (part v < part u ∧ lev v = (lev u + 1) % d) }
  have hpart : ∀ i ℓ, part (e (i, ℓ)) = i := fun i ℓ => by simp [part]
  have hlev : ∀ i ℓ, lev (e (i, ℓ)) = ℓ.val := fun i ℓ => by simp [lev]
  refine ⟨d * d, G, part, fun i => ⟨e (i, ⟨0, hd⟩), hpart _ _⟩, fun i => ?_, fun u v h => ?_,
    fun v j hj => ?_, ?_⟩
  · calc (Finset.univ.filter fun v => part v = i).card
        ≤ (Finset.univ : Finset (Fin d)).card :=
          Finset.card_le_card_of_injOn (fun v => (e.symm v).2) (fun _ _ => Finset.mem_univ _)
            (fun u hu v hv h => by
              have hu' : part u = i := (Finset.mem_filter.1 hu).2
              have hv' : part v = i := (Finset.mem_filter.1 hv).2
              apply e.symm.injective
              exact Prod.ext (hu'.trans hv'.symm) h)
      _ = d := by simp
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne
    · exact h.ne'
  · obtain ⟨⟨j', ℓ'⟩, rfl⟩ := e.surjective v
    rw [hpart] at hj
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨e (j, ℓ'), hpart _ _, Or.inl ⟨by rw [hpart, hpart]; exact h, by rw [hlev, hlev]⟩⟩
    · refine ⟨e (j, ⟨(ℓ'.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩), hpart _ _,
        Or.inr ⟨by rw [hpart, hpart]; exact h, ?_⟩⟩
      rw [hlev, hlev]
      simp only
      rw [Nat.mod_add_mod, show ℓ'.val + d - 1 + 1 = ℓ'.val + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ℓ'.isLt]
  · rintro ⟨m, c, hinj, hadj⟩
    have hne : ∀ r, part (c r) ≠ part (c (r + 1)) := fun r => by
      rcases hadj r with ⟨h, -⟩ | ⟨h, -⟩
      · exact h.ne
      · exact h.ne'
    -- the number of descents around the cycle
    let δ : Fin (m + 1) → ℕ := fun r => if part (c (r + 1)) < part (c r) then 1 else 0
    have hstep : ∀ r, ((lev (c (r + 1)) : ℕ) : ZMod d) = (lev (c r) : ZMod d) + (δ r : ZMod d) := by
      intro r
      rcases hadj r with ⟨h, h'⟩ | ⟨h, h'⟩
      · have : ¬ part (c (r + 1)) < part (c r) := not_lt.2 h.le
        simp only [δ, this, ↓reduceIte, Nat.cast_zero, add_zero, h']
      · simp only [δ, h, ↓reduceIte, h', ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    have hrot : ∀ f : Fin (m + 1) → ZMod d, ∑ r, f (r + 1) = ∑ r, f r := fun f =>
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun r => rfl)
    have hD : ((∑ r, δ r : ℕ) : ZMod d) = 0 := by
      have h1 := hrot fun r => (lev (c r) : ZMod d)
      simp only [hstep, Finset.sum_add_distrib] at h1
      rw [Nat.cast_sum]
      simpa using h1
    have hrotZ : ∀ f : Fin (m + 1) → ℤ, ∑ r, f (r + 1) = ∑ r, f r := fun f =>
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun r => rfl)
    have hdesc : ∃ r, part (c (r + 1)) < part (c r) := by
      by_contra h
      push Not at h
      have hlt : ∀ r ∈ Finset.univ, ((part (c r)).val : ℤ) < (part (c (r + 1))).val := by
        intro r _
        have := lt_of_le_of_ne (h r) (hne r)
        exact_mod_cast this
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      rw [hrotZ fun r => ((part (c r)).val : ℤ)] at this
      exact lt_irrefl _ this
    have hasc : ∃ r, part (c r) < part (c (r + 1)) := by
      by_contra h
      push Not at h
      have hlt : ∀ r ∈ Finset.univ, ((part (c (r + 1))).val : ℤ) < (part (c r)).val := by
        intro r _
        have := lt_of_le_of_ne (h r) (hne r).symm
        exact_mod_cast this
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      rw [hrotZ fun r => ((part (c r)).val : ℤ)] at this
      exact lt_irrefl _ this
    obtain ⟨r₁, hr₁⟩ := hdesc
    obtain ⟨r₀, hr₀⟩ := hasc
    have hδ1 : ∀ r, δ r ≤ 1 := fun r => by simp only [δ]; split_ifs <;> omega
    have hDpos : 0 < ∑ r, δ r :=
      Finset.sum_pos' (fun r _ => Nat.zero_le _) ⟨r₁, Finset.mem_univ _, by simp [δ, hr₁]⟩
    have hDle : ∑ r, δ r ≤ m := by
      have hδ0 : δ r₀ = 0 := by simp [δ, not_lt.2 hr₀.le]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hδ0, zero_add]
      calc ∑ r ∈ Finset.univ.erase r₀, δ r ≤ ∑ _r ∈ Finset.univ.erase r₀, 1 :=
            Finset.sum_le_sum fun r _ => hδ1 r
        _ = m := by simp
    have hmd : m + 1 ≤ d := by
      simpa using Fintype.card_le_of_injective _ hinj
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 hD
    have := Nat.le_of_dvd hDpos hdvd
    omega

-- When every vertex has an incoming neighbour in each other part, choosing one vertex in each of
-- the `k ≥ 1` nonempty parts so that each chosen vertex has a chosen incoming neighbour gives a
-- rainbow cycle.
theorem hasRainbowCycle_of_selection (s : Fin k → Fin n) (hs : ∀ i, part (s i) = i)
    (hgood : ∀ i, ∃ j, j ≠ i ∧ G.Adj (s j) (s i)) (hk : 0 < k) : HasRainbowCycle G part := by
  classical
  choose pred hpred using hgood
  let J : ℕ → Fin k := fun t => Nat.rec (motive := fun _ => Fin k) ⟨0, hk⟩ (fun _ i => pred i) t
  have hJ : ∀ t, J (t + 1) = pred (J t) := fun t => rfl
  have hrep : ∃ b, ∃ a < b, J a = J b := by
    obtain ⟨x, hx, y, hy, hxy, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (k + 1)) (t := (Finset.univ : Finset (Fin k))) (by simp) (f := J)
      (fun _ _ => Finset.mem_univ _)
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨y, x, hlt, h⟩
    · exact ⟨x, y, hlt, h.symm⟩
  let b := Nat.find hrep
  obtain ⟨a, hab, hJab⟩ := Nat.find_spec hrep
  have hdist : ∀ x y, x < y → y < b → J x ≠ J y := fun x y hxy hyb h =>
    Nat.find_min hrep hyb ⟨x, hxy, h⟩
  refine hasRainbowCycle_of_seq (part := part) (fun r => s (J (b - r))) (b - a) (by omega)
    (fun r hr => ?_) ?_ (fun r r' hr hr' h => ?_)
  · have : b - r = (b - (r + 1)) + 1 := by omega
    simp only [this, hJ]
    exact (hpred _).2
  · simp only [show b - (b - a - 1) = a + 1 by omega, hJ, Nat.sub_zero]
    rw [← hJab]
    exact (hpred _).2
  · simp only [hs] at h
    -- the indices `b - r` and `b - r'` lie in `(a, b]`, where `J b = J a`
    by_contra hne
    have key : ∀ x, a < x → x ≤ b → ∃ x', a ≤ x' ∧ x' < b ∧ J x' = J x ∧ (x = b → x' = a) ∧
        (x < b → x' = x) := by
      intro x hx1 hx2
      rcases Nat.lt_or_ge x b with hxb | hxb
      · exact ⟨x, by omega, hxb, rfl, fun h => by omega, fun _ => rfl⟩
      · have hxb' : x = b := by omega
        exact ⟨a, le_rfl, hab, by rw [hxb', hJab], fun _ => rfl, fun h => by omega⟩
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5⟩ := key (b - r) (by omega) (by omega)
    obtain ⟨y, hy1, hy2, hy3, hy4, hy5⟩ := key (b - r') (by omega) (by omega)
    have hxy : x ≠ y := by
      intro hxy
      rcases Nat.lt_or_ge (b - r) b with h1 | h1 <;> rcases Nat.lt_or_ge (b - r') b with h2 | h2
      · rw [hx5 h1, hy5 h2] at hxy
        omega
      · rw [hx5 h1, hy4 (by omega)] at hxy
        omega
      · rw [hx4 (by omega), hy5 h2] at hxy
        omega
      · omega
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact hdist x y hlt hy2 (by rw [hx3, hy3, h])
    · exact hdist y x hlt hx2 (by rw [hx3, hy3, h])

-- If `k (1 - 1/d)^(k - 1) < 1`, a digraph with `k ≥ 1` nonempty parts of at most `d` vertices
-- each, and an incoming neighbour of every vertex in each other part, has a rainbow cycle: some
-- choice of one vertex per part gives every chosen vertex a chosen incoming neighbour, as the
-- choices that fail at a part are fewer than all choices.
theorem hasRainbowCycle_of_mul_pow_lt (hsurj : Function.Surjective part)
    (hcard : ∀ i, (Finset.univ.filter fun v => part v = i).card ≤ d)
    (hin : ∀ v j, j ≠ part v → ∃ u, part u = j ∧ G.Adj u v) (hk : 0 < k)
    (h : (k : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1) < 1) : HasRainbowCycle G part := by
  classical
  obtain ⟨Vs, hVsdef⟩ : ∃ Vs : Fin k → Finset (Fin n),
      Vs = fun i => Finset.univ.filter fun v => part v = i := ⟨_, rfl⟩
  have hVs : ∀ i v, v ∈ Vs i ↔ part v = i := fun i v => by simp [hVsdef]
  have hcard' : ∀ i, (Vs i).card ≤ d := fun i => by rw [hVsdef]; exact hcard i
  have hVpos : ∀ i, 0 < (Vs i).card := fun i => by
    obtain ⟨v, hv⟩ := hsurj i
    exact Finset.card_pos.2 ⟨v, (hVs i v).2 hv⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin k → Fin n), S = Fintype.piFinset Vs := ⟨_, rfl⟩
  have hScard : S.card = ∏ i, (Vs i).card := by rw [hSdef, Fintype.card_piFinset]
  have hSmem : ∀ s, s ∈ S ↔ ∀ i, s i ∈ Vs i := fun s => by rw [hSdef, Fintype.mem_piFinset]
  obtain ⟨Bad, hBaddef⟩ : ∃ Bad : Fin k → Finset (Fin k → Fin n),
      Bad = fun i => S.filter fun s => ∀ j, j ≠ i → ¬ G.Adj (s j) (s i) := ⟨_, rfl⟩
  have hBadmem : ∀ i s, s ∈ Bad i ↔ s ∈ S ∧ ∀ j, j ≠ i → ¬ G.Adj (s j) (s i) := fun i s => by
    rw [hBaddef, Finset.mem_filter]
  -- the choices failing at part `i`
  have hBad : ∀ i, ((Bad i).card : ℝ) ≤
      (Vs i).card * ∏ j ∈ Finset.univ.erase i, (((Vs j).card : ℝ) - 1) := by
    intro i
    have hsub : Bad i ⊆ (Vs i).biUnion fun v => Fintype.piFinset fun j =>
        if j = i then {v} else (Vs j).filter fun u => ¬ G.Adj u v := by
      intro s hs
      obtain ⟨hsS, hsi⟩ := (hBadmem i s).1 hs
      have hsS' := (hSmem s).1 hsS
      refine Finset.mem_biUnion.2 ⟨s i, hsS' i, Fintype.mem_piFinset.2 fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp
      · simp only [hji, ↓reduceIte, Finset.mem_filter]
        exact ⟨hsS' j, hsi j hji⟩
    have hfib : ∀ v ∈ Vs i, ((Fintype.piFinset fun j =>
        if j = i then {v} else (Vs j).filter fun u => ¬ G.Adj u v).card : ℝ) ≤
          ∏ j ∈ Finset.univ.erase i, (((Vs j).card : ℝ) - 1) := by
      intro v hv
      have hvi : part v = i := (hVs i v).1 hv
      rw [Fintype.card_piFinset, Nat.cast_prod]
      rw [← Finset.prod_erase _ (a := i) (by simp)]
      refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hji, ↓reduceIte]
      obtain ⟨u, hu, huv⟩ := hin v j (by rw [hvi]; exact hji)
      have hlt : ((Vs j).filter fun u => ¬ G.Adj u v).card < (Vs j).card :=
        Finset.card_lt_card (Finset.filter_ssubset.2 ⟨u, (hVs j u).2 hu, by simpa using huv⟩)
      have : ((((Vs j).filter fun u => ¬ G.Adj u v).card : ℕ) : ℝ) ≤ ((Vs j).card : ℝ) - 1 := by
        have : ((Vs j).filter fun u => ¬ G.Adj u v).card + 1 ≤ (Vs j).card := hlt
        have := (Nat.cast_le (α := ℝ)).2 this
        push_cast at this
        linarith
      exact this
    calc ((Bad i).card : ℝ) ≤ ((Vs i).biUnion fun v => Fintype.piFinset fun j =>
          if j = i then {v} else (Vs j).filter fun u => ¬ G.Adj u v).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Vs i, ((Fintype.piFinset fun j =>
          if j = i then {v} else (Vs j).filter fun u => ¬ G.Adj u v).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Vs i, ∏ j ∈ Finset.univ.erase i, (((Vs j).card : ℝ) - 1) :=
          Finset.sum_le_sum hfib
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- each such bound is at most `|S| (1 - 1/d)^(k - 1)`
  have hratio : ∀ i, ((Vs i).card : ℝ) * ∏ j ∈ Finset.univ.erase i, (((Vs j).card : ℝ) - 1) ≤
      (S.card : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1) := by
    intro i
    have hS : (S.card : ℝ) = (Vs i).card * ∏ j ∈ Finset.univ.erase i, ((Vs j).card : ℝ) := by
      rw [hScard, Nat.cast_prod]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hfac : ∀ j, (((Vs j).card : ℝ) - 1) = (Vs j).card * (1 - 1 / ((Vs j).card : ℝ)) := by
      intro j
      have : ((Vs j).card : ℝ) ≠ 0 := by exact_mod_cast (hVpos j).ne'
      field_simp
    rw [hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
    calc ∏ j ∈ Finset.univ.erase i, (1 - 1 / ((Vs j).card : ℝ))
        ≤ ∏ _j ∈ Finset.univ.erase i, (1 - 1 / (d : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
          · have : (1 : ℝ) ≤ (Vs j).card := by exact_mod_cast hVpos j
            rw [sub_nonneg]
            exact div_le_one_of_le₀ this (by positivity)
          · have h1 : (0 : ℝ) < (Vs j).card := by exact_mod_cast hVpos j
            have h2 : ((Vs j).card : ℝ) ≤ d := by exact_mod_cast hcard' j
            have : 1 / (d : ℝ) ≤ 1 / ((Vs j).card : ℝ) := one_div_le_one_div_of_le h1 h2
            linarith
      _ = (1 - 1 / (d : ℝ)) ^ (k - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  -- so the failing choices are fewer than all choices
  have hSpos : (0 : ℝ) < S.card := by
    rw [hScard, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast hVpos i
  have hlt : ((Finset.univ.biUnion Bad).card : ℝ) < S.card := by
    calc ((Finset.univ.biUnion Bad).card : ℝ) ≤ ∑ i, ((Bad i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (S.card : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1) :=
          Finset.sum_le_sum fun i _ => (hBad i).trans (hratio i)
      _ = (S.card : ℝ) * ((k : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < S.card := by
          calc (S.card : ℝ) * ((k : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1)) < S.card * 1 :=
                mul_lt_mul_of_pos_left h hSpos
            _ = S.card := mul_one _
  have hex : ∃ s ∈ S, s ∉ Finset.univ.biUnion Bad := by
    by_contra hall
    push Not at hall
    have : S ⊆ Finset.univ.biUnion Bad := fun s hs => hall s hs
    have := Finset.card_le_card this
    have : (S.card : ℝ) ≤ (Finset.univ.biUnion Bad).card := by exact_mod_cast this
    linarith
  obtain ⟨s, hsS, hsBad⟩ := hex
  have hsS' := (hSmem s).1 hsS
  refine hasRainbowCycle_of_selection s (fun i => (hVs i (s i)).1 (hsS' i)) (fun i => ?_) hk
  by_contra hno
  push Not at hno
  exact hsBad (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hBadmem i s).2
    ⟨hsS, fun j hj => hno j hj⟩⟩)

end RainbowCycleNumber

/-- The rainbow cycle number `R(d)`, for `d ≥ 1`, is the largest number of nonempty parts
in a finite partite directed graph with at most `d` vertices in each part, an incoming
neighbor of every vertex in each other part, and no rainbow directed cycle. The greatest-element
characterization includes both attainment and finiteness. Parts are nonempty, as for a partition.

Sources: B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, and P. Misra,
*Improving EFX Guarantees through Rainbow Cycle Number*, EC 2021, arXiv:2103.01628;
H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, and R. Mehta,
*EFX: A Simpler Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number*,
EC 2023, Operations Research (2024), arXiv:2205.07638. -/
public noncomputable def rainbowCycleNumber (d : ℕ) (hd : 1 ≤ d) :
    {r : ℕ // IsGreatest {k | RainbowCycleNumber.AdmissiblePartCount d k} r} := by
  classical
  refine ⟨Nat.findGreatest (RainbowCycleNumber.AdmissiblePartCount d) (d ^ 4 + d), ?_, ?_⟩
  · exact Nat.findGreatest_spec (m := 1) (le_trans hd (Nat.le_add_left d (d ^ 4)))
      (RainbowCycleNumber.admissiblePartCount_one hd)
  · intro k hk
    exact Nat.le_findGreatest (RainbowCycleNumber.le_of_admissiblePartCount hk) hk

/-! ### The bound `(1 + o(1)) d log d` -/

namespace RainbowCycleNumber

variable {k d : ℕ}

-- An admissible number `k ≥ 1` of parts has `k (1 - 1/d)^(k - 1) ≥ 1`.
theorem one_le_mul_pow_of_admissiblePartCount (h : AdmissiblePartCount d k) (hk : 0 < k) :
    1 ≤ (k : ℝ) * (1 - 1 / (d : ℝ)) ^ (k - 1) := by
  obtain ⟨n, G, part, hsurj, hcard, -, hin, hno⟩ := h
  by_contra hlt
  exact hno (hasRainbowCycle_of_mul_pow_lt hsurj hcard hin hk (not_le.1 hlt))

-- `x ↦ x exp (-(x - 1)/d)` decreases on `[d, ∞)`.
theorem mul_exp_le_mul_exp {d' x y : ℝ} (hd' : 0 < d') (hy : d' ≤ y) (hxy : y ≤ x) :
    x * Real.exp (-(x - 1) / d') ≤ y * Real.exp (-(y - 1) / d') := by
  have hy0 : 0 < y := hd'.trans_le hy
  have hsplit : Real.exp (-(x - 1) / d') = Real.exp (-(y - 1) / d') * Real.exp (-(x - y) / d') := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  -- `x exp (-(x - y)/d') ≤ y`, as `x ≤ y + y (x - y)/d' ≤ y exp ((x - y)/d')`
  have h1 : x ≤ y * Real.exp ((x - y) / d') := by
    have h2 := Real.add_one_le_exp ((x - y) / d')
    have h3 : x - y ≤ y * ((x - y) / d') := by
      rw [mul_div_assoc', le_div_iff₀ hd']
      nlinarith
    nlinarith
  have h4 : Real.exp (-(x - y) / d') * Real.exp ((x - y) / d') = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have h5 : Real.exp (-(x - y) / d') * x ≤ y :=
    calc Real.exp (-(x - y) / d') * x
        ≤ Real.exp (-(x - y) / d') * (y * Real.exp ((x - y) / d')) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = y := by rw [mul_comm y, ← mul_assoc, h4, one_mul]
  calc x * (Real.exp (-(y - 1) / d') * Real.exp (-(x - y) / d'))
      = Real.exp (-(y - 1) / d') * (Real.exp (-(x - y) / d') * x) := by ring
    _ ≤ Real.exp (-(y - 1) / d') * y := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = y * Real.exp (-(y - 1) / d') := mul_comm _ _

-- For every `ε > 0`, eventually `R(d) ≤ (1 + ε) d log d`.
theorem exists_le_mul_log (ε : ℝ) (hε : 0 < ε) : ∃ D : ℕ, ∀ d (hd : 1 ≤ d), D ≤ d →
    ((rainbowCycleNumber d hd).1 : ℝ) ≤ (1 + ε) * d * Real.log d := by
  set c : ℝ := 1 / (2 * (1 + ε) * Real.exp 1) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    (Asymptotics.isLittleO_iff.1 (isLittleO_log_rpow_atTop hε) hc)
  refine ⟨max 3 ⌈X⌉₊, fun d hd hD => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast le_of_max_le_left hD
  have hdX : X ≤ d := (Nat.le_ceil X).trans (by exact_mod_cast le_of_max_le_right hD)
  have hd0 : (0 : ℝ) < d := by linarith
  set L := Real.log d with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt hd0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  -- `log d ≤ c d^ε`
  have hlog : L ≤ c * (d : ℝ) ^ ε := by
    have := hX d hdX
    rwa [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at this
  set r := (rainbowCycleNumber d hd).1 with hr
  have hadm : AdmissiblePartCount d r := (rainbowCycleNumber d hd).2.1
  have hr1 : 1 ≤ r := (rainbowCycleNumber d hd).2.2 (admissiblePartCount_one hd)
  by_contra hgt
  push Not at hgt
  set k₀ : ℝ := (1 + ε) * d * L with hk₀
  have hk₀d : (d : ℝ) ≤ k₀ := by
    have : (1 : ℝ) ≤ (1 + ε) * L := by nlinarith
    calc (d : ℝ) = 1 * d := (one_mul _).symm
      _ ≤ ((1 + ε) * L) * d := mul_le_mul_of_nonneg_right this hd0.le
      _ = k₀ := by rw [hk₀]; ring
  -- `r (1 - 1/d)^(r - 1) ≤ r exp (-(r - 1)/d) ≤ k₀ exp (-(k₀ - 1)/d) < 1`
  have hpow : (1 - 1 / (d : ℝ)) ^ (r - 1) ≤ Real.exp (-((r : ℝ) - 1) / d) := by
    have h1 : 1 - 1 / (d : ℝ) ≤ Real.exp (-1 / d) := by
      have := Real.add_one_le_exp (-1 / (d : ℝ))
      rw [neg_div] at this ⊢
      linarith
    have h0 : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd0]
      linarith
    calc (1 - 1 / (d : ℝ)) ^ (r - 1) ≤ Real.exp (-1 / d) ^ (r - 1) := pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (-((r : ℝ) - 1) / d) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [Nat.cast_sub hr1]
          push_cast
          ring
  have hmono := mul_exp_le_mul_exp hd0 hk₀d hgt.le
  have hk₀val : k₀ * Real.exp (-(k₀ - 1) / d) ≤ 1 / 2 := by
    have hsplit : k₀ * Real.exp (-(k₀ - 1) / d) =
        (1 + ε) * L * Real.exp (1 / d) * ((d : ℝ) * Real.exp (-L)) * Real.exp (-(ε * L)) := by
      rw [hk₀]
      have : -((1 + ε) * d * L - 1) / d = 1 / d + -L + -(ε * L) := by
        field_simp
        ring
      rw [this, Real.exp_add, Real.exp_add]
      ring
    have hdL : (d : ℝ) * Real.exp (-L) = 1 := by
      rw [Real.exp_neg, hL, Real.exp_log hd0]
      field_simp
    have hdε : Real.exp (ε * L) = (d : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos hd0, hL, mul_comm]
    have he : Real.exp (1 / d) ≤ Real.exp 1 := by
      rw [Real.exp_le_exp, div_le_one hd0]
      linarith
    rw [hsplit, hdL, mul_one, Real.exp_neg, hdε]
    have hdεpos : (0 : ℝ) < (d : ℝ) ^ ε := by positivity
    rw [mul_inv_le_iff₀ hdεpos]
    calc (1 + ε) * L * Real.exp (1 / d) ≤ (1 + ε) * L * Real.exp 1 :=
          mul_le_mul_of_nonneg_left he (by nlinarith)
      _ ≤ (1 + ε) * (c * (d : ℝ) ^ ε) * Real.exp 1 := by
          gcongr
      _ = 1 / 2 * (d : ℝ) ^ ε := by
          rw [hcdef]
          field_simp
  have := one_le_mul_pow_of_admissiblePartCount hadm (by omega)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have : (r : ℝ) * (1 - 1 / (d : ℝ)) ^ (r - 1) ≤ (r : ℝ) * Real.exp (-((r : ℝ) - 1) / d) :=
    mul_le_mul_of_nonneg_left hpow hr0
  linarith

end RainbowCycleNumber

/-! ### The theorem -/

/-- **Upper bounds on the rainbow cycle number.** For every `d ≥ 1` (`hd`), the rainbow cycle number
`R(d)` (`rainbowCycleNumber d hd`) satisfies `d ≤ R(d) ≤ d ^ 4 + d`, and for every `ε > 0` there is
a `D` such that `R(d) ≤ (1 + ε) d log d` (natural logarithm) for every `d ≥ D`. Moreover, every
digraph `G` on `Fin n` whose vertices are split by `part : Fin n → Fin k` into `k > d ^ 4 + d`
nonempty parts of at most `d` vertices each, in which every vertex has an incoming neighbour in each
other part, has a rainbow cycle: a directed cycle of positive length whose vertices lie in pairwise
distinct parts (`RainbowCycleNumber.HasRainbowCycle`).

Source: B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta and P. Misra, "Improving envy freeness up
to any good guarantees through rainbow cycle number", Mathematics of Operations Research 49(4)
(2024), 2323–2340 (EC 2021: "Improving EFX guarantees through rainbow cycle number"); numbering of
arXiv:2103.01628v1 (the version read): Theorem 3, for `R(d) ≤ d ^ 4 + d` and the rainbow cycle,
which the source proves in Section 5 by backward tracing and pigeonhole, rerouting through bypass
parts that it chooses with representative sets, while the proof here chooses them greedily; and
Lemma 22, with its digraph, for `R(d) ≥ d`. H. Akrami, N. Alon, B. R. Chaudhury, J. Garg,
K. Mehlhorn and R. Mehta, "EFX: a simpler approach and an (almost) optimal guarantee via rainbow
cycle number", EC 2023; Operations Research 73(2) (2025), 738–751; numbering of arXiv:2205.07638v2
(the version read, titled "EFX allocations: simplifications and improvements"): Theorem 11, stated
there as `R(d) ≤ (1 + o(1)) d log d`, which the source proves by a probabilistic argument over the
choices of one vertex per part, while the proof here counts those choices instead. -/
theorem rainbowCycleNumber_bounds :
    (∀ d (hd : 1 ≤ d), d ≤ (rainbowCycleNumber d hd).1 ∧ (rainbowCycleNumber d hd).1 ≤ d ^ 4 + d) ∧
    (∀ {n k d : ℕ} (G : Digraph (Fin n)) (part : Fin n → Fin k), Function.Surjective part →
      (∀ i, (Finset.univ.filter fun v => part v = i).card ≤ d) →
      (∀ v j, j ≠ part v → ∃ u, part u = j ∧ G.Adj u v) → d ^ 4 + d < k →
      RainbowCycleNumber.HasRainbowCycle G part) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d (hd : 1 ≤ d), D ≤ d →
      ((rainbowCycleNumber d hd).1 : ℝ) ≤ (1 + ε) * d * Real.log d :=
  ⟨fun d hd => ⟨(rainbowCycleNumber d hd).2.2 (RainbowCycleNumber.admissiblePartCount_self hd),
      RainbowCycleNumber.le_of_admissiblePartCount (rainbowCycleNumber d hd).2.1⟩,
    fun _ _ hsurj hcard hin hk => RainbowCycleNumber.hasRainbowCycle_of_lt hsurj hcard hin hk,
    RainbowCycleNumber.exists_le_mul_log⟩

end

end MetaMathlibExt
