/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Counterexamples to Thomassé's directed path bound

For girth `g ≥ 4`, lift the loopless complete digraph on seven base vertices. Give one base
vertex a chain of length `⌊g / 2⌋` and each of the others a chain of length `⌈g / 2⌉`, with six
vertices at each internal layer. Each exit leads to any other base vertex. Distinct entries
into base vertices account for the length of a simple path, up to its initial and final layers.

The construction is from Cheng and Keevash, *On the length of directed paths in digraphs*,
SIAM J. Discrete Math. 38 (2024), 3134–3139, Proposition 2 and Section 2. The proof below
uses only a weaker path-length estimate, sufficient to refute the bound for every `g ≥ 4`.

<https://arxiv.org/abs/2402.16776>
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted

/-- The digraph `G` has a directed cycle through `m + 1` distinct vertices: an injective
`c : Fin (m + 1) → V` with an arc from `c i` to `c (i + 1)` for every `i`, indices taken mod
`m + 1`. For `m = 0` this is a loop, for `m = 1` a pair of opposite arcs. -/
def HasDirCycle {V : Type} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ c : Fin (m + 1) → V, Function.Injective c ∧ ∀ i : Fin (m + 1), G.Adj (c i) (c (i + 1))

/-- The digraph `G` has girth `g`: it has a directed cycle with `g` vertices (so `g ≥ 1`) and no
directed cycle with fewer vertices. -/
def HasGirth {V : Type} (G : Digraph V) (g : ℕ) : Prop :=
  1 ≤ g ∧ HasDirCycle G (g - 1) ∧ ∀ m : ℕ, m + 1 < g → ¬ HasDirCycle G m

/-- The digraph `G` has a directed path with `l` arcs: distinct vertices `p 0, …, p l` with an arc
from `p i` to `p (i + 1)` for every `i < l`. -/
def HasDirPath {V : Type} (G : Digraph V) (l : ℕ) : Prop :=
  ∃ p : Fin (l + 1) → V, Function.Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

/-- Thomassé's path bound for girth `g`: every finite digraph `G` of girth `g` has a directed path
with `δ⁺ (g - 1)` arcs, where `δ⁺ = min_v |{w | v → w}|` is its minimum out-degree. -/
def ThomasseBoundForGirth (g : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), HasGirth G g →
    HasDirPath G ((⨅ v : V, {w : V | G.Adj v w}.ncard) * (g - 1))

/-- Thomassé's conjecture holds for at least one girth `g ≥ 4` (the AIM note leaves `g = 3`
open). -/
def thomassePathBoundForSomeGirthAtLeastFour : Prop :=
  ∃ g : ℕ, 4 ≤ g ∧ ThomasseBoundForGirth g

open scoped BigOperators

private def chainLength (a b : ℕ) (i : Fin 7) : ℕ := if i = 0 then a else b

private abbrev Vertex (a b : ℕ) :=
  Σ i : Fin 7, Option (Fin (chainLength a b i - 1) × Fin 6)

private def root {a b : ℕ} (i : Fin 7) : Vertex a b := ⟨i, none⟩

private def level {a b : ℕ} (v : Vertex a b) : ℕ :=
  match v.2 with
  | none => 0
  | some (j, _) => j.val + 1

private theorem eq_root {a b : ℕ} {v : Vertex a b} (h : level v = 0) : v = root v.1 := by
  obtain ⟨i, w⟩ := v
  cases w with
  | none => rfl
  | some j => simp [level] at h

private theorem level_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (v : Vertex a b) :
    level v < chainLength a b v.1 := by
  have hpos : 0 < chainLength a b v.1 := by
    unfold chainLength
    split <;> assumption
  obtain ⟨i, w⟩ := v
  cases w with
  | none => exact hpos
  | some j =>
    have hj := j.1.isLt
    change j.1.val + 1 < chainLength a b i
    omega

private def lifted (a b : ℕ) : Digraph (Vertex a b) where
  Adj u v :=
    if level u + 1 < chainLength a b u.1 then u.1 = v.1 ∧ level v = level u + 1
    else u.1 ≠ v.1 ∧ level v = 0

private def remaining {a b : ℕ} (v : Vertex a b) : ℕ := chainLength a b v.1 - 1 - level v

private def entryWeight {a b : ℕ} (v : Vertex a b) : ℕ :=
  if level v = 0 then chainLength a b v.1 else 0

-- The remaining length decreases by one at a step, except for the new chain at an entry.
private theorem step_weight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u v : Vertex a b}
    (h : (lifted a b).Adj u v) : remaining v + 1 = remaining u + entryWeight v := by
  have hu := level_lt ha hb u
  have hv := level_lt ha hb v
  unfold remaining entryWeight
  change (if level u + 1 < chainLength a b u.1 then
    u.1 = v.1 ∧ level v = level u + 1 else u.1 ≠ v.1 ∧ level v = 0) at h
  split at h
  · have he := congrArg (chainLength a b) h.1
    rw [ite_eq_right (by omega : level v ≠ 0)]
    omega
  · rw [ite_eq_left h.2]
    omega

private theorem group_step {a b : ℕ} {u v : Vertex a b} (h : (lifted a b).Adj u v) :
    u.1 = v.1 ↔ level v ≠ 0 := by
  change (if level u + 1 < chainLength a b u.1 then
    u.1 = v.1 ∧ level v = level u + 1 else u.1 ≠ v.1 ∧ level v = 0) at h
  split at h
  · simp [h.1, h.2]
  · simp [h.1, h.2]

private theorem six_le_outDegree {a b : ℕ} (u : Vertex a b) :
    6 ≤ {v : Vertex a b | (lifted a b).Adj u v}.ncard := by
  classical
  let S : Set (Vertex a b) := {v | (lifted a b).Adj u v}
  let : Fintype S := Fintype.ofFinite _
  change 6 ≤ S.ncard
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcount (f : Fin 6 → S) (hf : Function.Injective f) : 6 ≤ Fintype.card S := by
    simpa using Fintype.card_le_of_injective f hf
  by_cases h : level u + 1 < chainLength a b u.1
  · have hlt : level u < chainLength a b u.1 - 1 := by omega
    let v (i : Fin 6) : Vertex a b := ⟨u.1, some (⟨level u, hlt⟩, i)⟩
    refine hcount (fun i => ⟨v i, ?_⟩) ?_
    · change (lifted a b).Adj u (v i)
      unfold lifted
      dsimp only
      rw [ite_eq_left h]
      exact ⟨rfl, rfl⟩
    · intro i j e
      have e' := congrArg (fun w : S => w.val.2.map Prod.snd) e
      simpa [v] using e'
  · refine hcount (fun i => ⟨root (u.1.succAbove i), ?_⟩) ?_
    · change (lifted a b).Adj u (root (u.1.succAbove i))
      unfold lifted
      dsimp only
      rw [ite_eq_right h]
      exact ⟨Fin.ne_succAbove _ _, rfl⟩
    · intro i j e
      exact Fin.succAbove_right_injective (congrArg (fun w : S => w.val.1) e)

private theorem short_path {a b l : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hp : HasDirPath (lifted a b) l) : l + 1 ≤ 8 * b := by
  classical
  obtain ⟨p, hp, arc⟩ := hp
  have hb : 0 < b := by omega
  have hL (v : Vertex a b) : chainLength a b v.1 ≤ b := by
    unfold chainLength
    split <;> omega
  have hs : (∑ i : Fin l, remaining (p i.succ)) + l =
      (∑ i : Fin l, remaining (p i.castSucc)) + (∑ i : Fin l, entryWeight (p i.succ)) := by
    simpa [Finset.sum_add_distrib] using (Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun (i : Fin l) (_ : i ∈ Finset.univ) => step_weight ha hb (arc i)))
  have ht := (Fin.sum_univ_succ (fun i => remaining (p i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => remaining (p i)))
  let I := (Finset.univ : Finset (Fin l)).filter (fun i => level (p i.succ) = 0)
  have hI : I.card ≤ 7 := by
    have h := Finset.card_le_card_of_injOn (t := Finset.univ)
      (fun i : Fin l => (p i.succ).1) (s := I) (fun _ _ => Finset.mem_univ _) (by
        intro i hi j hj he
        have hi' : level (p i.succ) = 0 := (Finset.mem_filter.mp hi).2
        have hj' : level (p j.succ) = 0 := (Finset.mem_filter.mp hj).2
        have e : p i.succ = p j.succ := (eq_root hi').trans
          ((congrArg root he).trans (eq_root hj').symm)
        exact Fin.succ_injective _ (hp e))
    simpa using h
  have hw : (∑ i : Fin l, entryWeight (p i.succ)) ≤ 7 * b := by
    calc
      _ = ∑ i ∈ I, chainLength a b (p i.succ).1 := by rw [Finset.sum_filter]; rfl
      _ ≤ ∑ _i ∈ I, b := Finset.sum_le_sum (fun i _ => hL (p i.succ))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right b hI
  have hr : remaining (p 0) < b := by
    have := hL (p 0)
    unfold remaining
    omega
  omega

private theorem cycle_length_ge {a b m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hc : HasDirCycle (lifted a b) m) : a + b ≤ m + 1 := by
  classical
  obtain ⟨c, hc, arc⟩ := hc
  have hb : 0 < b := by omega
  let e := Equiv.addRight (1 : Fin (m + 1))
  have he (i : Fin (m + 1)) : e i = i + 1 := rfl
  have hw : (∑ i : Fin (m + 1), remaining (c (i + 1))) + (m + 1) =
      (∑ i : Fin (m + 1), remaining (c i)) +
        (∑ i : Fin (m + 1), entryWeight (c (i + 1))) := by
    simpa [Finset.sum_add_distrib] using (Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun (i : Fin (m + 1)) (_ : i ∈ Finset.univ) => step_weight ha hb (arc i)))
  have sw := Equiv.sum_comp e (fun i => remaining (c i))
  simp only [he] at sw
  have swe := Equiv.sum_comp e (fun i => entryWeight (c i))
  simp only [he] at swe
  have length_eq : (∑ i : Fin (m + 1), entryWeight (c i)) = m + 1 := by omega
  obtain ⟨i, hi⟩ : ∃ i, level (c (i + 1)) = 0 := by
    by_contra! h
    have z : (∑ i : Fin (m + 1), entryWeight (c (i + 1))) = 0 := by
      simp [entryWeight, h]
    omega
  obtain ⟨j, hj, hij⟩ : ∃ j, level (c (j + 1)) = 0 ∧ j ≠ i := by
    by_contra! h
    let d (j : Fin (m + 1)) : ℤ := (c (j + 1)).1.val - (c j).1.val
    have sum_zero : (∑ j, d j) = 0 := by
      have eq := Equiv.sum_comp e (fun j => ((c j).1.val : ℤ))
      simp only [he] at eq
      simp [d, Finset.sum_sub_distrib, eq]
    have only : (∑ j, d j) = d i := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro k _ hki
      have hl : level (c (k + 1)) ≠ 0 := fun hk => hki (h k hk)
      have hg := (group_step (arc k)).mpr hl
      simp [d, hg]
    have neq : (c i).1 ≠ (c (i + 1)).1 := fun h' =>
      (group_step (arc i)).mp h' hi
    apply neq
    apply Fin.ext
    have hd : d i = 0 := only.symm.trans sum_zero
    dsimp [d] at hd
    omega
  have hdiff : (c (i + 1)).1 ≠ (c (j + 1)).1 := by
    intro same
    have h := (eq_root hi).trans ((congrArg root same).trans (eq_root hj).symm)
    exact hij (e.injective (hc h)).symm
  have htwo : a + b ≤ entryWeight (c (i + 1)) + entryWeight (c (j + 1)) := by
    by_cases h0 : (c (i + 1)).1 = 0
    · have h1 : (c (j + 1)).1 ≠ 0 := fun hz => hdiff (h0.trans hz.symm)
      simp [entryWeight, hi, hj, chainLength, h0, h1]
    · by_cases h1 : (c (j + 1)).1 = 0 <;>
        simp only [entryWeight, hi, hj, ite_true, chainLength, h0, h1, ite_false] <;> omega
  have hpair : (∑ k ∈ {i, j}, entryWeight (c (k + 1))) ≤
      ∑ k : Fin (m + 1), entryWeight (c (k + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (Ne.symm hij)] at hpair
  omega

private def vertexAt {a b : ℕ} (i : Fin 7) (n : ℕ) (h : n < chainLength a b i) : Vertex a b :=
  if hz : n = 0 then root i else ⟨i, some (⟨n - 1, by omega⟩, 0)⟩

private theorem vertexAt_group {a b : ℕ} (i : Fin 7) (n : ℕ) (h : n < chainLength a b i) :
    (vertexAt i n h).1 = i := by simp [vertexAt, root]; split <;> rfl

private theorem vertexAt_level {a b : ℕ} (i : Fin 7) (n : ℕ) (h : n < chainLength a b i) :
    level (vertexAt i n h) = n := by
  unfold vertexAt
  split
  · simp [root, level, *]
  · simp only [level]
    omega

-- The two shortest distinct chains provide a cycle of total length `a + b`.
private theorem cycle_two_chains {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    HasDirCycle (lifted a b) (a + b - 1) := by
  let k := a + b - 1 + 1
  have hk : k = a + b := by dsimp [k]; omega
  have h0 : chainLength a b 0 = a := by simp [chainLength]
  have h1 : chainLength a b 1 = b := by
    have h : (1 : Fin 7) ≠ 0 := by decide
    simp [chainLength, h]
  let c (i : Fin k) : Vertex a b :=
    if h : i.val < a then vertexAt 0 i.val (by omega)
    else vertexAt 1 (i.val - a) (by have := i.isLt; omega)
  have group (i : Fin k) : (c i).1 = if i.val < a then 0 else 1 := by
    unfold c
    split <;> simp [vertexAt_group, *]
  have lev (i : Fin k) : level (c i) = if i.val < a then i.val else i.val - a := by
    unfold c
    split <;> simp [vertexAt_level, *]
  refine ⟨c, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have er := congrArg level h
    have eg := congrArg (fun v : Vertex a b => v.1) h
    rw [lev, lev] at er
    rw [group, group] at eg
    by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
      simp [hi, hj] at eg er ⊢ <;> omega
  · intro i
    have ib := i.isLt
    have hmk : 1 < k := by omega
    have hs : (i + 1).val = (i.val + 1) % k := by
      change (i.val + 1 % k) % k = (i.val + 1) % k
      rw [Nat.mod_eq_of_lt hmk]
    have hd : (0 : Fin 7) ≠ 1 := by decide
    change (if level (c i) + 1 < chainLength a b (c i).1 then
      (c i).1 = (c (i + 1)).1 ∧ level (c (i + 1)) = level (c i) + 1
      else (c i).1 ≠ (c (i + 1)).1 ∧ level (c (i + 1)) = 0)
    rw [group, group, lev, lev, hs]
    by_cases hw : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hw]
      by_cases hi : i.val < a <;> by_cases hj : i.val + 1 < a
      · simp [hi, hj, h0]
      · have heq : i.val + 1 = a := by omega
        simp [hi, h0, heq, hd]
      · omega
      · have hbnd : i.val - a + 1 < b := by omega
        have heq : i.val + 1 - a = i.val - a + 1 := by omega
        simp [hi, hj, h1, hbnd, heq]
    · have heq : i.val + 1 = k := by omega
      rw [heq, Nat.mod_self]
      have hi : ¬ i.val < a := by omega
      have hbnd : ¬ i.val - a + 1 < b := by omega
      simp [hi, ha, h1, hbnd, Ne.symm hd]

private theorem lift_girth {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    HasGirth (lifted a b) (a + b) :=
  ⟨by omega, cycle_two_chains ha (by omega), fun _ h nc =>
    (Nat.not_lt_of_ge (cycle_length_ge ha hab nc)) h⟩

/-- For every girth at least four there is a finite digraph whose longest directed path is
shorter than the minimum out-degree times one less than the girth. This gives the negation of
the stated girth-by-girth path bound, without making a claim for girth three. -/
theorem thomassePathBoundForSomeGirthAtLeastFour_refuted :
    ¬ thomassePathBoundForSomeGirthAtLeastFour := by
  classical
  rintro ⟨g, hg, universal⟩
  let a := g / 2
  let b := g - a
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hsum : a + b = g := by dsimp [a, b]; omega
  let : Nonempty (Vertex a b) := ⟨root 0⟩
  let I := ⨅ v : Vertex a b, {w : Vertex a b | (lifted a b).Adj v w}.ncard
  have hI : 6 ≤ I := le_ciInf fun v => six_le_outDegree v
  have hr : HasGirth (lifted a b) g := hsum ▸ lift_girth ha hab
  have hp : HasDirPath (lifted a b) (I * (g - 1)) := universal _ _ hr
  have h := short_path ha hab hp
  have hlow := Nat.mul_le_mul_right (g - 1) hI
  dsimp [a, b] at h
  omega

end MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted
