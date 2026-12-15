/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRMultigraph
public import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral

/-!
# The configuration multigraph is simple with probability bounded below

Under (G1) (`SquareSumBound`) and `X₀ / n → μ > 0`, the uniform matching of the half-edges gives
a simple multigraph with probability bounded away from `0` (`eventually_card_simple_ge`). This is
the sufficiency half of Janson (2006), Corollary 1.2(i). The proof here is different from
Janson's method of moments: it applies the lopsided Lovász local lemma
(`lovasz_local_lemma_lopsided_finite`) to the loops and pairs of parallel edges, with an explicit
bound (`card_simple_ge`).

The negative dependence the local lemma needs is proved here with a switching (`card_switch`):
conjugating a matching that pairs `a` with `b` by the transposition of `b` and an outside
half-edge `c` pairs `a` with `c`, and this map is injective and keeps every event that avoids `a`
and `b`. The switching is the standard one; Janson (2006) uses the same switching in Section 5
(arXiv:math/0609802v1, p. 11), after McKay. The counting bounds derived from it
(`card_pair_avoid_le`, `card_two_pairs_avoid_le`) are derived here. Lu and Székely
(arXiv:0905.3983v4) prove this negative dependence for random perfect matchings (Theorem 3, p. 7),
by induction on the number of points, and apply the lopsided local lemma to the short cycles,
loops and multiple edges included, of the configuration model: with regular degrees in
Section 5.2 (Theorem 7, p. 18, proved on pp. 19–21), and with degree sequences whose degrees are
all at least 2, with average at least 3 and under growth conditions, in Section 5.3 (Theorem 9,
p. 26).

## References

* [S. Janson, *The probability that a random multigraph is simple* (Corollary 1.2, p. 3; the
  switching, Section 5, p. 11)][janson2006multigraph]
* [L. Lu and L. A. Székely, *A new asymptotic enumeration technique: the Lovász Local Lemma*
  (Theorem 3, p. 7; Section 5.2, Theorem 7, pp. 18–21; Section 5.3, Theorem 9,
  p. 26)][lu2014enumeration]
* [Y. Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 lecture notes, Fall 2022
  (Section 6.5, pp. 93–94)][zhao2024probmethods]
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology

variable {n : ℕ} {d : Fin n → ℕ}

/-! ### The switching -/

-- Conjugating a matching by the transposition of `b` and `c`.
private def conjSwap (σ : Matching d) (b c : HalfEdge d) : Matching d :=
  ⟨Equiv.swap b c * σ.1 * Equiv.swap b c, fun h => by
    refine ⟨fun hh => (σ.2 (Equiv.swap b c h)).1 ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply] at hh
      calc σ.1 (Equiv.swap b c h) = Equiv.swap b c (Equiv.swap b c (σ.1 (Equiv.swap b c h))) :=
            (Equiv.swap_apply_self _ _ _).symm
        _ = Equiv.swap b c h := by rw [hh]
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_self, (σ.2 _).2]⟩

private theorem conjSwap_apply (σ : Matching d) (b c h : HalfEdge d) :
    (conjSwap σ b c).1 h = Equiv.swap b c (σ.1 (Equiv.swap b c h)) := rfl

private theorem conjSwap_conjSwap (σ : Matching d) (b c : HalfEdge d) :
    conjSwap (conjSwap σ b c) b c = σ := by
  apply Subtype.ext
  refine Equiv.ext fun h => ?_
  simp [conjSwap_apply, Equiv.swap_apply_self]

private theorem conjSwap_apply_left {τ : Matching d} {a b c : HalfEdge d} (hτ : τ.1 a = b)
    (hab : a ≠ b)
    (hac : a ≠ c) : (conjSwap τ b c).1 a = c := by
  rw [conjSwap_apply, Equiv.swap_apply_of_ne_of_ne hab hac, hτ, Equiv.swap_apply_left]

/-- A pair of the switched matching away from `{a, b}` is a pair of the original one. -/
private theorem apply_of_conjSwap_apply {τ : Matching d} {a b c x y : HalfEdge d} (hτ : τ.1 a = b)
    (hab : a ≠ b) (hca : c ≠ a) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (h : (conjSwap τ b c).1 x = y) : τ.1 x = y := by
  have hτb : τ.1 b = a := by rw [← hτ]; exact (τ.2 a).2
  rw [conjSwap_apply] at h
  by_cases hxc : x = c
  · rw [hxc, Equiv.swap_apply_right, hτb, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hca)] at h
    exact absurd h.symm hya
  · rw [Equiv.swap_apply_of_ne_of_ne hxb hxc] at h
    by_cases hτc : τ.1 x = c
    · rw [hτc, Equiv.swap_apply_right] at h; exact absurd h.symm hyb
    · by_cases hτb' : τ.1 x = b
      · have : x = a := by
          have := congrArg τ.1 hτb'
          rw [(τ.2 x).2, hτb] at this; exact this
        exact absurd this hxa
      · rwa [Equiv.swap_apply_of_ne_of_ne hτb' hτc] at h

/-- A pair of the original matching away from `{b, c}` stays a pair of the switched one. -/
private theorem conjSwap_apply_of_apply {τ : Matching d} {b c x y : HalfEdge d} (hxb : x ≠ b)
    (hxc : x ≠ c) (hyb : y ≠ b) (hyc : y ≠ c) (h : τ.1 x = y) : (conjSwap τ b c).1 x = y := by
  rw [conjSwap_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc, h,
    Equiv.swap_apply_of_ne_of_ne hyb hyc]

/-- **The switching count.** Let `a ≠ b` lie in `D`, and let `P` be a property of matchings kept
by switching any matching `τ` with `τ a = b` at any `c ∉ D` (`conjSwap τ b c` pairs `a` with `c`
and `b` with `τ c`). Then the matchings with `P` that pair `a` with `b` are at most a fraction
`1 / (X₀ - |D| + 1)` of the matchings with `P`. -/
private theorem card_switch {a b : HalfEdge d} (hab : a ≠ b) (D : Finset (HalfEdge d)) (ha : a ∈ D)
    (hb : b ∈ D) (P : Matching d → Prop) [DecidablePred P]
    (hP : ∀ τ : Matching d, τ.1 a = b → P τ → ∀ c ∉ D, P (conjSwap τ b c)) :
    (univ.filter fun σ : Matching d => P σ ∧ σ.1 a = b).card *
        (Fintype.card (HalfEdge d) - D.card + 1) ≤ (univ.filter P).card := by
  classical
  set T := univ.filter fun σ : Matching d => P σ ∧ σ.1 a = b
  set C := Dᶜ
  have hCcard : C.card = Fintype.card (HalfEdge d) - D.card := card_compl D
  have hmaps : ∀ p ∈ T ×ˢ C, conjSwap p.1 b p.2 ∈
      univ.filter (fun σ : Matching d => P σ ∧ ¬ σ.1 a = b) := by
    intro p hp
    obtain ⟨hpT, hpC⟩ := mem_product.mp hp
    have hτ := (mem_filter.mp hpT).2
    have hc : p.2 ∉ D := mem_compl.mp hpC
    have hac : a ≠ p.2 := fun h => hc (h ▸ ha)
    have hbc : b ≠ p.2 := fun h => hc (h ▸ hb)
    refine mem_filter.mpr ⟨mem_univ _, hP p.1 hτ.2 hτ.1 p.2 hc, ?_⟩
    rw [conjSwap_apply_left hτ.2 hab hac]
    exact Ne.symm hbc
  have hinj : Set.InjOn (fun p : Matching d × HalfEdge d => conjSwap p.1 b p.2) ↑(T ×ˢ C) := by
    intro p hp q hq hpq
    obtain ⟨hpT, hpC⟩ := mem_product.mp hp
    obtain ⟨hqT, hqC⟩ := mem_product.mp hq
    have hτp := (mem_filter.mp hpT).2.2
    have hτq := (mem_filter.mp hqT).2.2
    have hpa : a ≠ p.2 := fun h => (mem_compl.mp hpC) (h ▸ ha)
    have hqa : a ≠ q.2 := fun h => (mem_compl.mp hqC) (h ▸ ha)
    simp only at hpq
    have h2 : p.2 = q.2 := by
      have := congrArg (fun σ : Matching d => σ.1 a) hpq
      rwa [conjSwap_apply_left hτp hab hpa, conjSwap_apply_left hτq hab hqa] at this
    have h1 : p.1 = q.1 := by
      have := congrArg (fun σ => conjSwap σ b p.2) hpq
      rwa [conjSwap_conjSwap, h2, conjSwap_conjSwap] at this
    exact Prod.ext h1 h2
  have h1 := card_le_card_of_injOn _ (by intro p hp; exact hmaps p hp) hinj
  rw [card_product] at h1
  have h2 : (univ.filter P).card = T.card +
      (univ.filter (fun σ : Matching d => P σ ∧ ¬ σ.1 a = b)).card := by
    rw [← card_filter_add_card_filter_not (s := univ.filter P) (fun σ : Matching d => σ.1 a = b),
      filter_filter, filter_filter]
  rw [h2, ← hCcard, mul_add, mul_one]
  omega

/-! ### Loops and pairs of parallel edges -/

-- Indices of the bad events: a loop `(a, b)` or a pair of parallel edges `(h₁, g₁, h₂, g₂)`.
private abbrev BadIdx (d : Fin n → ℕ) : Type :=
  (HalfEdge d × HalfEdge d) ⊕ (HalfEdge d × HalfEdge d × HalfEdge d × HalfEdge d)

-- A loop pairs two distinct half-edges of one vertex; parallel edges pair two distinct
-- half-edges of one vertex with two distinct half-edges of another.
private def BadIdx.Valid : BadIdx d → Prop
  | .inl (a, b) => a ≠ b ∧ a.1 = b.1
  | .inr (h₁, g₁, h₂, g₂) => h₁ ≠ h₂ ∧ h₁.1 = h₂.1 ∧ g₁ ≠ g₂ ∧ g₁.1 = g₂.1 ∧ h₁.1 ≠ g₁.1

-- The event that the matching contains the pairs of a bad index.
private def BadIdx.event : BadIdx d → Set (Matching d)
  | .inl (a, b) => {σ | σ.1 a = b}
  | .inr (h₁, g₁, h₂, g₂) => {σ | σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂}

-- The half-edges of a bad index.
private def BadIdx.supp : BadIdx d → Finset (HalfEdge d)
  | .inl (a, b) => {a, b}
  | .inr (h₁, g₁, h₂, g₂) => {h₁, g₁, h₂, g₂}

/-- Switching at a pair `{a, b}` keeps away every bad event whose half-edges avoid `a` and `b`. -/
private theorem not_mem_event_conjSwap {τ : Matching d} {a b c : HalfEdge d} (hτ : τ.1 a = b)
    (hab : a ≠ b) (hca : c ≠ a) {j : BadIdx d} (hja : a ∉ j.supp)
    (hjb : b ∉ j.supp) (hnot : τ ∉ j.event) : conjSwap τ b c ∉ j.event := by
  rcases j with ⟨x, y⟩ | ⟨h₁, g₁, h₂, g₂⟩
  · simp only [BadIdx.supp, mem_insert, mem_singleton, not_or] at hja hjb
    simp only [BadIdx.event, Set.mem_ofPred_eq] at hnot ⊢
    exact fun h => hnot (apply_of_conjSwap_apply hτ hab hca (Ne.symm hja.1) (Ne.symm hjb.1)
      (Ne.symm hja.2) (Ne.symm hjb.2) h)
  · simp only [BadIdx.supp, mem_insert, mem_singleton, not_or] at hja hjb
    simp only [BadIdx.event, Set.mem_ofPred_eq, not_and] at hnot ⊢
    intro h1 h2
    exact hnot (apply_of_conjSwap_apply hτ hab hca (Ne.symm hja.1) (Ne.symm hjb.1)
      (Ne.symm hja.2.1) (Ne.symm hjb.2.1) h1)
      (apply_of_conjSwap_apply hτ hab hca (Ne.symm hja.2.2.1) (Ne.symm hjb.2.2.1)
        (Ne.symm hja.2.2.2) (Ne.symm hjb.2.2.2) h2)

open Classical in
/-- **Negative dependence for one pair.** If every event of `S` avoids `a` and `b`, then the
matchings avoiding `S` that pair `a` with `b` are at most a fraction `1 / (X₀ - 1)` of the
matchings avoiding `S`. -/
private theorem card_pair_avoid_le {a b : HalfEdge d} (hab : a ≠ b) (S : Finset (BadIdx d))
    (hS : ∀ j ∈ S, a ∉ j.supp ∧ b ∉ j.supp) :
    (univ.filter fun σ : Matching d => σ.1 a = b ∧ ∀ j ∈ S, σ ∉ j.event).card *
        (Fintype.card (HalfEdge d) - 1) ≤
      (univ.filter fun σ : Matching d => ∀ j ∈ S, σ ∉ j.event).card := by
  have h := card_switch hab {a, b} (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    (fun σ : Matching d => ∀ j ∈ S, σ ∉ j.event) (fun τ hτ hP c hc j hj => by
      simp only [mem_insert, mem_singleton, not_or] at hc
      exact not_mem_event_conjSwap hτ hab hc.1 (hS j hj).1 (hS j hj).2 (hP j hj))
  rw [card_pair hab] at h
  have hm : 2 ≤ Fintype.card (HalfEdge d) := by
    rw [← card_pair hab]; exact card_le_univ _
  have e : Fintype.card (HalfEdge d) - 2 + 1 = Fintype.card (HalfEdge d) - 1 := by omega
  rw [e] at h
  convert h using 3
  ext σ; simp only [mem_filter, mem_univ, true_and]; tauto

open Classical in
/-- **Negative dependence for two pairs.** -/
private theorem card_two_pairs_avoid_le {h₁ g₁ h₂ g₂ : HalfEdge d}
    (hv : BadIdx.Valid (.inr (h₁, g₁, h₂, g₂))) (S : Finset (BadIdx d))
    (hS : ∀ j ∈ S, Disjoint j.supp {h₁, g₁, h₂, g₂}) :
    (univ.filter fun σ : Matching d => (σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂) ∧ ∀ j ∈ S, σ ∉ j.event).card *
        ((Fintype.card (HalfEdge d) - 3) * (Fintype.card (HalfEdge d) - 1)) ≤
      (univ.filter fun σ : Matching d => ∀ j ∈ S, σ ∉ j.event).card := by
  obtain ⟨hh, hhv, hg, hgv, hhg⟩ := hv
  have h1g1 : h₁ ≠ g₁ := fun e => hhg (congrArg Sigma.fst e)
  have h1g2 : h₁ ≠ g₂ := fun e => hhg (by rw [e, ← hgv])
  have g1h2 : g₁ ≠ h₂ := fun e => hhg (by rw [hhv, e])
  have h2g2 : h₂ ≠ g₂ := fun e => hhg (by rw [hhv, e, ← hgv])
  have hnot : ∀ j ∈ S, ∀ x ∈ ({h₁, g₁, h₂, g₂} : Finset (HalfEdge d)), x ∉ j.supp :=
    fun j hj x hx hxj => Finset.disjoint_left.mp (hS j hj) hxj hx
  set D : Finset (HalfEdge d) := {h₁, g₁, h₂, g₂}
  have hDcard : D.card = 4 := by
    simp only [D]
    rw [card_insert_of_notMem (by simp [h1g1, hh, h1g2]),
      card_insert_of_notMem (by simp [g1h2, hg]), card_pair h2g2]
  -- step 1: the pair `(h₁, g₁)` inside the matchings pairing `h₂` with `g₂`
  have step1 := card_switch h1g1 D (by simp [D]) (by simp [D])
    (fun σ : Matching d => (∀ j ∈ S, σ ∉ j.event) ∧ σ.1 h₂ = g₂) (fun τ hτ hP c hc => by
      simp only [D, mem_insert, mem_singleton, not_or] at hc
      refine ⟨fun j hj => not_mem_event_conjSwap hτ h1g1 hc.1
        (hnot j hj h₁ (by simp [D])) (hnot j hj g₁ (by simp [D])) (hP.1 j hj), ?_⟩
      exact conjSwap_apply_of_apply (Ne.symm g1h2) (Ne.symm hc.2.2.1) (Ne.symm hg)
        (Ne.symm hc.2.2.2) hP.2)
  -- step 2: the pair `(h₂, g₂)`
  have step2 := card_pair_avoid_le h2g2 S (fun j hj =>
    ⟨hnot j hj h₂ (by simp [D]), hnot j hj g₂ (by simp [D])⟩)
  rw [hDcard] at step1
  have hm : 4 ≤ Fintype.card (HalfEdge d) := by rw [← hDcard]; exact card_le_univ _
  have e : Fintype.card (HalfEdge d) - 4 + 1 = Fintype.card (HalfEdge d) - 3 := by omega
  rw [e] at step1
  have hset1 : (univ.filter fun σ : Matching d =>
      ((∀ j ∈ S, σ ∉ j.event) ∧ σ.1 h₂ = g₂) ∧ σ.1 h₁ = g₁) =
      univ.filter fun σ : Matching d => (σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂) ∧ ∀ j ∈ S, σ ∉ j.event := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; tauto
  have hset2 : (univ.filter fun σ : Matching d => (∀ j ∈ S, σ ∉ j.event) ∧ σ.1 h₂ = g₂) =
      univ.filter fun σ : Matching d => σ.1 h₂ = g₂ ∧ ∀ j ∈ S, σ ∉ j.event := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hset1, hset2] at step1
  calc _ = (univ.filter fun σ : Matching d =>
        (σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂) ∧ ∀ j ∈ S, σ ∉ j.event).card *
          (Fintype.card (HalfEdge d) - 3) * (Fintype.card (HalfEdge d) - 1) := by ring
    _ ≤ (univ.filter fun σ : Matching d => σ.1 h₂ = g₂ ∧ ∀ j ∈ S, σ ∉ j.event).card *
          (Fintype.card (HalfEdge d) - 1) := Nat.mul_le_mul_right _ step1
    _ ≤ _ := step2

/-- A matching avoiding every bad event is simple. -/
private theorem isSimple_of_avoid {σ : Matching d} (h : ∀ e : BadIdx d, e.Valid → σ ∉ e.event) :
    IsSimple σ := by
  have hloop : ∀ i, mult σ i i = 0 := by
    intro i
    rw [mult, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx1, hx2⟩
    exact h (.inl (x, σ.1 x)) ⟨Ne.symm (σ.2 x).1, by rw [hx1, hx2]⟩ rfl
  refine ⟨hloop, fun i j => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlt
  simp only [mem_filter, mem_univ, true_and] at hx hy
  by_cases hij : i = j
  · subst hij
    have := hloop i
    rw [this] at hlt; exact absurd hlt (by norm_num)
  · refine h (.inr (x, σ.1 x, y, σ.1 y)) ⟨hxy, by rw [hx.1, hy.1], fun e => hxy (σ.1.injective e),
      by rw [hx.2, hy.2], by rw [hx.1, hx.2]; exact hij⟩ ⟨rfl, rfl⟩

/-! ### Sums over the bad events -/

/-- The number of half-edges at `v`. -/
private theorem sum_fiber (v : Fin n) :
    ∑ b : HalfEdge d, (if v = b.1 then (1 : ℝ) else 0) = d v := by
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have := card_filter_halfEdge (d := d) (fun i => v = i)
  rw [this]
  push_cast
  rw [sum_filter, sum_ite_eq]
  simp

/-- `∑_{a, b} [a, b at one vertex] = ∑_i d_i²`. -/
private theorem sum_same_vertex :
    ∑ a : HalfEdge d, ∑ b : HalfEdge d, (if a.1 = b.1 then (1 : ℝ) else 0) =
      ∑ i, (d i : ℝ) ^ 2 := by
  simp_rw [sum_fiber]
  rw [show (∑ a : HalfEdge d, (d a.1 : ℝ)) = ∑ i, ∑ _k : Fin (d i), (d i : ℝ) from
    Fintype.sum_sigma (fun x : HalfEdge d => (d x.1 : ℝ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

private theorem sum_fiber' (v : Fin n) :
    ∑ b : HalfEdge d, (if b.1 = v then (1 : ℝ) else 0) = d v := by
  rw [← sum_fiber v]; exact sum_congr rfl fun b _ => by simp only [eq_comm]

private theorem sum_quad {α : Type*} [Fintype α] (F G : α → α → ℝ) :
    ∑ p : α × α × α × α, F p.1 p.2.2.1 * G p.2.1 p.2.2.2 =
      (∑ a, ∑ b, F a b) * (∑ a, ∑ b, G a b) := by
  simp only [Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]

-- The weight of a bad event: `1 / (X₀ - 1)` for a loop, `1 / ((X₀ - 3)(X₀ - 1))` for a pair of
-- parallel edges (an upper bound on its conditional probability, `card_pair_avoid_le` and
-- `card_two_pairs_avoid_le`).
private noncomputable def badWeight (d : Fin n → ℕ) : BadIdx d → ℝ
  | .inl _ => 1 / ((Fintype.card (HalfEdge d) : ℝ) - 1)
  | .inr _ => 1 / (((Fintype.card (HalfEdge d) : ℝ) - 3) * ((Fintype.card (HalfEdge d) : ℝ) - 1))

open Classical in
/-- **The total weight of the bad events** is at most `Q / (X₀ - 1) + Q² / ((X₀ - 3)(X₀ - 1))`
with `Q = ∑ d_i²`. -/
private theorem sum_badWeight_le (hm : (3 : ℝ) < Fintype.card (HalfEdge d)) :
    ∑ e : BadIdx d, (if e.Valid then badWeight d e else 0) ≤
      (∑ i, (d i : ℝ) ^ 2) / ((Fintype.card (HalfEdge d) : ℝ) - 1) +
        (∑ i, (d i : ℝ) ^ 2) ^ 2 /
          (((Fintype.card (HalfEdge d) : ℝ) - 3) * ((Fintype.card (HalfEdge d) : ℝ) - 1)) := by
  set m : ℝ := (Fintype.card (HalfEdge d) : ℝ)
  have hc1 : 0 ≤ 1 / (m - 1) := by apply div_nonneg zero_le_one; linarith
  have hc2 : 0 ≤ 1 / ((m - 3) * (m - 1)) := by
    apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · calc ∑ p : HalfEdge d × HalfEdge d, (if BadIdx.Valid (Sum.inl p) then
          badWeight d (Sum.inl p) else 0)
        ≤ ∑ p : HalfEdge d × HalfEdge d,
            (if p.1.1 = p.2.1 then (1 : ℝ) else 0) * (1 / (m - 1)) := by
          refine sum_le_sum fun p _ => ?_
          by_cases hv : BadIdx.Valid (Sum.inl p)
          · have h2 : p.1.1 = p.2.1 := hv.2
            simp only [hv, h2, ↓reduceIte, one_mul]
            rfl
          · simp only [hv, ↓reduceIte]
            exact mul_nonneg (by split_ifs <;> norm_num) hc1
      _ = (∑ i, (d i : ℝ) ^ 2) / (m - 1) := by
          rw [← sum_mul, Fintype.sum_prod_type, sum_same_vertex, mul_one_div]
  · calc ∑ p : HalfEdge d × HalfEdge d × HalfEdge d × HalfEdge d,
          (if BadIdx.Valid (Sum.inr p) then badWeight d (Sum.inr p) else 0)
        ≤ ∑ p : HalfEdge d × HalfEdge d × HalfEdge d × HalfEdge d,
            (if p.1.1 = p.2.2.1.1 then (1 : ℝ) else 0) *
              (if p.2.1.1 = p.2.2.2.1 then (1 : ℝ) else 0) * (1 / ((m - 3) * (m - 1))) := by
          refine sum_le_sum fun p _ => ?_
          by_cases hv : BadIdx.Valid (Sum.inr p)
          · have h1 : p.1.1 = p.2.2.1.1 := hv.2.1
            have h2 : p.2.1.1 = p.2.2.2.1 := hv.2.2.2.1
            simp only [hv, h1, h2, ↓reduceIte, one_mul]
            rfl
          · simp only [hv, ↓reduceIte]
            exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
              hc2
      _ = (∑ i, (d i : ℝ) ^ 2) ^ 2 / ((m - 3) * (m - 1)) := by
          have hq := sum_quad (fun a b : HalfEdge d => if a.1 = b.1 then (1 : ℝ) else 0)
            (fun a b : HalfEdge d => if a.1 = b.1 then (1 : ℝ) else 0)
          rw [← sum_mul, hq, sum_same_vertex, ← sq, mul_one_div]

private theorem sum_same_vertex_mem (h : HalfEdge d) :
    ∑ a : HalfEdge d, ∑ b : HalfEdge d, (if a.1 = b.1 then (1 : ℝ) else 0) *
      ((if a = h then 1 else 0) + (if b = h then 1 else 0)) = 2 * d h.1 := by
  have e1 : ∑ a : HalfEdge d, ∑ b : HalfEdge d, (if a.1 = b.1 then (1 : ℝ) else 0) *
      (if a = h then 1 else 0) = d h.1 := by
    rw [sum_comm]
    simp_rw [mul_ite, mul_one, mul_zero]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    exact sum_fiber h.1
  have e2 : ∑ a : HalfEdge d, ∑ b : HalfEdge d, (if a.1 = b.1 then (1 : ℝ) else 0) *
      (if b = h then 1 else 0) = d h.1 := by
    simp_rw [mul_ite, mul_one, mul_zero]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    exact sum_fiber' h.1
  simp_rw [mul_add, sum_add_distrib]
  rw [e1, e2]; ring

open Classical in
/-- **The weight of the bad events through a half-edge** is at most
`2 d_v / (X₀ - 1) + 4 d_v Q / ((X₀ - 3)(X₀ - 1))`, where `v` is the vertex of `h` and
`Q = ∑ d_i²`. -/
private theorem sum_badWeight_mem_le (hm : (3 : ℝ) < Fintype.card (HalfEdge d)) (h : HalfEdge d) :
    ∑ e : BadIdx d, (if e.Valid ∧ h ∈ e.supp then badWeight d e else 0) ≤
      2 * d h.1 / ((Fintype.card (HalfEdge d) : ℝ) - 1) +
        4 * d h.1 * (∑ i, (d i : ℝ) ^ 2) /
          (((Fintype.card (HalfEdge d) : ℝ) - 3) * ((Fintype.card (HalfEdge d) : ℝ) - 1)) := by
  set m : ℝ := (Fintype.card (HalfEdge d) : ℝ)
  have hc1 : 0 ≤ 1 / (m - 1) := by apply div_nonneg zero_le_one; linarith
  have hc2 : 0 ≤ 1 / ((m - 3) * (m - 1)) := by
    apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
  have hind : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
    split_ifs <;> norm_num
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · calc ∑ p : HalfEdge d × HalfEdge d, (if BadIdx.Valid (Sum.inl p) ∧ h ∈ BadIdx.supp
          (Sum.inl p) then badWeight d (Sum.inl p) else 0)
        ≤ ∑ p : HalfEdge d × HalfEdge d, (if p.1.1 = p.2.1 then (1 : ℝ) else 0) *
            ((if p.1 = h then 1 else 0) + (if p.2 = h then 1 else 0)) * (1 / (m - 1)) := by
          refine sum_le_sum fun p _ => ?_
          by_cases hv : BadIdx.Valid (Sum.inl p) ∧ h ∈ BadIdx.supp (Sum.inl p)
          · have h2 : p.1.1 = p.2.1 := hv.1.2
            have hmem : h = p.1 ∨ h = p.2 := by
              have := hv.2; simp only [BadIdx.supp, mem_insert, mem_singleton] at this
              exact this
            simp only [hv, h2, ↓reduceIte, one_mul]
            change 1 / (m - 1) ≤ _
            rcases hmem with rfl | rfl
            · simp only [↓reduceIte]
              have := hind (p.2 = p.1)
              nlinarith
            · simp only [↓reduceIte]
              have := hind (p.1 = p.2)
              nlinarith
          · simp only [hv, ↓reduceIte]
            exact mul_nonneg (mul_nonneg (hind _) (add_nonneg (hind _) (hind _))) hc1
      _ = 2 * d h.1 / (m - 1) := by
          rw [← sum_mul, Fintype.sum_prod_type, sum_same_vertex_mem, mul_one_div]
  · set F0 : HalfEdge d → HalfEdge d → ℝ := fun a b => if a.1 = b.1 then 1 else 0
    set F1 : HalfEdge d → HalfEdge d → ℝ := fun a b =>
      (if a.1 = b.1 then 1 else 0) * ((if a = h then 1 else 0) + (if b = h then 1 else 0))
    calc ∑ p : HalfEdge d × HalfEdge d × HalfEdge d × HalfEdge d,
          (if BadIdx.Valid (Sum.inr p) ∧ h ∈ BadIdx.supp (Sum.inr p) then
            badWeight d (Sum.inr p) else 0)
        ≤ ∑ p : HalfEdge d × HalfEdge d × HalfEdge d × HalfEdge d,
            (F1 p.1 p.2.2.1 * F0 p.2.1 p.2.2.2 + F0 p.1 p.2.2.1 * F1 p.2.1 p.2.2.2) *
              (1 / ((m - 3) * (m - 1))) := by
          refine sum_le_sum fun p _ => ?_
          obtain ⟨h₁, g₁, h₂, g₂⟩ := p
          by_cases hv : BadIdx.Valid (Sum.inr (h₁, g₁, h₂, g₂)) ∧
              h ∈ BadIdx.supp (Sum.inr (h₁, g₁, h₂, g₂))
          · have e1 : h₁.1 = h₂.1 := hv.1.2.1
            have e2 : g₁.1 = g₂.1 := hv.1.2.2.2.1
            have hmem : h = h₁ ∨ h = g₁ ∨ h = h₂ ∨ h = g₂ := by
              have := hv.2; simp only [BadIdx.supp, mem_insert, mem_singleton] at this
              exact this
            simp only [hv]
            change 1 / ((m - 3) * (m - 1)) ≤ _
            simp only [F0, F1, e1, e2, ↓reduceIte, one_mul, mul_one]
            have k1 := hind (h₁ = h); have k2 := hind (h₂ = h)
            have k3 := hind (g₁ = h); have k4 := hind (g₂ = h)
            have hge : 1 ≤ ((if h₁ = h then (1 : ℝ) else 0) + if h₂ = h then 1 else 0) +
                ((if g₁ = h then 1 else 0) + if g₂ = h then 1 else 0) := by
              rcases hmem with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte] <;> linarith
            nlinarith
          · simp only [hv, ↓reduceIte]
            refine mul_nonneg (add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)) hc2 <;>
              simp only [F0, F1] <;>
              first
              | exact hind _
              | exact mul_nonneg (hind _) (add_nonneg (hind _) (hind _))
      _ = 4 * d h.1 * (∑ i, (d i : ℝ) ^ 2) / ((m - 3) * (m - 1)) := by
          rw [← sum_mul, sum_add_distrib, sum_quad F1 F0, sum_quad F0 F1]
          have h1 : ∑ a, ∑ b, F1 a b = 2 * d h.1 := sum_same_vertex_mem h
          have h0 : ∑ a, ∑ b, F0 a b = ∑ i, (d i : ℝ) ^ 2 := sum_same_vertex
          rw [h1, h0]
          field_simp
          ring

open Classical in
/-- **Negative dependence of the bad events**: the matchings avoiding events whose half-edges
avoid those of a bad event `e`, and lying in `e`, are at most a fraction `badWeight d e` of the
matchings avoiding those events. -/
private theorem card_event_avoid_le (hm : (5 : ℝ) ≤ Fintype.card (HalfEdge d)) (e : BadIdx d)
    (hv : e.Valid) (S' : Finset (BadIdx d)) (hS'disj : ∀ j ∈ S', Disjoint e.supp j.supp) :
    ((univ.filter fun σ : Matching d => σ ∈ e.event ∧ ∀ j ∈ S', σ ∉ j.event).card : ℝ) ≤
      badWeight d e * (univ.filter fun σ : Matching d => ∀ j ∈ S', σ ∉ j.event).card := by
  set m : ℝ := (Fintype.card (HalfEdge d) : ℝ) with hmdef
  have hc1 : 0 < m - 1 := by linarith
  have hc3 : 0 < m - 3 := by linarith
  rcases e with ⟨a, b⟩ | ⟨h₁, g₁, h₂, g₂⟩
  · have hS' : ∀ j ∈ S', a ∉ j.supp ∧ b ∉ j.supp := by
      intro j hj
      have := hS'disj j hj
      simp only [BadIdx.supp] at this
      exact ⟨fun h => Finset.disjoint_left.mp this (by simp) h,
        fun h => Finset.disjoint_left.mp this (by simp) h⟩
    have hc := card_pair_avoid_le hv.1 S' hS'
    have hm1 : 1 ≤ Fintype.card (HalfEdge d) := by
      have : (1 : ℝ) ≤ Fintype.card (HalfEdge d) := by linarith
      exact_mod_cast this
    have hcR : ((univ.filter fun σ : Matching d => σ.1 a = b ∧ ∀ j ∈ S', σ ∉ j.event).card :
        ℝ) * (m - 1) ≤ (univ.filter fun σ : Matching d => ∀ j ∈ S', σ ∉ j.event).card := by
      have := (Nat.cast_le (α := ℝ)).mpr hc
      rwa [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one] at this
    have heq : (univ.filter fun σ : Matching d =>
        σ ∈ BadIdx.event (.inl (a, b)) ∧ ∀ j ∈ S', σ ∉ j.event) =
        univ.filter fun σ : Matching d => σ.1 a = b ∧ ∀ j ∈ S', σ ∉ j.event :=
      filter_congr fun σ _ => Iff.rfl
    rw [heq]
    change _ ≤ 1 / (m - 1) * _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc1]; exact hcR
  · have hS' : ∀ j ∈ S', Disjoint j.supp {h₁, g₁, h₂, g₂} := fun j hj =>
      (hS'disj j hj).symm
    have hc := card_two_pairs_avoid_le hv S' hS'
    have hm3 : 3 ≤ Fintype.card (HalfEdge d) := by
      have : (3 : ℝ) ≤ Fintype.card (HalfEdge d) := by linarith
      exact_mod_cast this
    have hcR : ((univ.filter fun σ : Matching d =>
        (σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂) ∧ ∀ j ∈ S', σ ∉ j.event).card : ℝ) * ((m - 3) * (m - 1)) ≤
        (univ.filter fun σ : Matching d => ∀ j ∈ S', σ ∉ j.event).card := by
      have := (Nat.cast_le (α := ℝ)).mpr hc
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm3, Nat.cast_sub (by omega),
        Nat.cast_ofNat, Nat.cast_one] at this
    have heq : (univ.filter fun σ : Matching d =>
        σ ∈ BadIdx.event (.inr (h₁, g₁, h₂, g₂)) ∧ ∀ j ∈ S', σ ∉ j.event) =
        univ.filter fun σ : Matching d => (σ.1 h₁ = g₁ ∧ σ.1 h₂ = g₂) ∧ ∀ j ∈ S', σ ∉ j.event :=
      filter_congr fun σ _ => Iff.rfl
    rw [heq]
    change _ ≤ 1 / ((m - 3) * (m - 1)) * _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos hc3 hc1)]; exact hcR

/-! ### The local lemma -/

private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have hxa0 := h0 a (mem_insert_self a s)
    have hxa1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x a)
    nlinarith

private theorem exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp
    (-2 * x) ≤ 1 - x := by
  have he := Real.add_one_le_exp (2 * x)
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_comm₀ hpos (by linarith)]
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith

open Classical MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneralWanted in
/-- **The multigraph is simple with probability at least `exp(-4 (Q / (X₀ - 1) + Q² / ((X₀ - 3)
(X₀ - 1))))`** (with `Q = ∑ d_i²`), once `X₀ ≥ 5` and the local condition
`16 D / (X₀ - 1) + 32 D Q / ((X₀ - 3)(X₀ - 1)) ≤ 1 / 2` holds for some `D ≥ d_i` for all `i`.
The explicit bound is introduced here, from the lopsided local lemma applied to the loops and
pairs of parallel edges. -/
private theorem card_simple_ge [Nonempty (Matching d)] (hm : (5 : ℝ) ≤ Fintype.card (HalfEdge d))
    {D : ℝ} (hD : ∀ i, (d i : ℝ) ≤ D)
    (hloc : 16 * D / ((Fintype.card (HalfEdge d) : ℝ) - 1) + 32 * D * (∑ i, (d i : ℝ) ^ 2) /
      (((Fintype.card (HalfEdge d) : ℝ) - 3) * ((Fintype.card (HalfEdge d) : ℝ) - 1)) ≤ 1 / 2) :
    Real.exp (-4 * ((∑ i, (d i : ℝ) ^ 2) / ((Fintype.card (HalfEdge d) : ℝ) - 1) +
        (∑ i, (d i : ℝ) ^ 2) ^ 2 /
          (((Fintype.card (HalfEdge d) : ℝ) - 3) * ((Fintype.card (HalfEdge d) : ℝ) - 1)))) ≤
      ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) / Fintype.card (Matching d) := by
  set m : ℝ := (Fintype.card (HalfEdge d) : ℝ) with hmdef
  set Q : ℝ := ∑ i, (d i : ℝ) ^ 2 with hQdef
  set N : ℝ := (Fintype.card (Matching d) : ℝ) with hNdef
  have hN : 0 < N := by simp only [hNdef]; exact_mod_cast Fintype.card_pos
  have hc1 : 0 < m - 1 := by linarith
  have hc3 : 0 < m - 3 := by linarith
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have hD0 : 0 ≤ D := by
    by_cases hn : n = 0
    · subst hn
      have : (Fintype.card (HalfEdge d) : ℝ) = 0 := by
        rw [card_halfEdge]; simp
      linarith
    · exact le_trans (Nat.cast_nonneg _) (hD ⟨0, Nat.pos_of_ne_zero hn⟩)
  let I := {e : BadIdx d // e.Valid}
  let G : SimpleGraph I :=
    { Adj := fun i j => i ≠ j ∧ ¬ Disjoint i.1.supp j.1.supp
      symm := ⟨fun i j h => ⟨Ne.symm h.1, fun hd => h.2 hd.symm⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hw0 : ∀ e : BadIdx d, 0 ≤ badWeight d e := by
    intro e; cases e <;> simp only [badWeight]
    · exact div_nonneg zero_le_one hc1.le
    · exact div_nonneg zero_le_one (mul_pos hc3 hc1).le
  have hwle : ∀ e : BadIdx d, badWeight d e ≤ 1 / 4 := by
    intro e; cases e <;> simp only [badWeight]
    · rw [div_le_div_iff₀ hc1 (by norm_num)]; linarith
    · rw [div_le_div_iff₀ (mul_pos hc3 hc1) (by norm_num)]; nlinarith
  have hsub : ∀ f : BadIdx d → ℝ,
      ∑ j : I, f j.1 = ∑ e : BadIdx d, (if e.Valid then f e else 0) := by
    intro f
    rw [← sum_filter]
    exact (sum_subtype (univ.filter BadIdx.Valid) (fun e => by simp) f).symm
  have hsupp_card : ∀ e : BadIdx d, e.supp.card ≤ 4 := by
    intro e
    rcases e with ⟨a, b⟩ | ⟨h₁, g₁, h₂, g₂⟩
    · have a1 := card_insert_le a ({b} : Finset (HalfEdge d))
      simp only [BadIdx.supp, card_singleton] at a1 ⊢; omega
    · have a1 := card_insert_le h₁ ({g₁, h₂, g₂} : Finset (HalfEdge d))
      have a2 := card_insert_le g₁ ({h₂, g₂} : Finset (HalfEdge d))
      have a3 := card_insert_le h₂ ({g₂} : Finset (HalfEdge d))
      rw [card_singleton] at a3
      simp only [BadIdx.supp]; omega
  -- the local condition
  have hper : ∀ h : HalfEdge d, ∑ j : I, (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) ≤
      2 * (2 * D / (m - 1) + 4 * D * Q / ((m - 3) * (m - 1))) := by
    intro h
    rw [hsub (fun e => if h ∈ e.supp then 2 * badWeight d e else 0)]
    have h1 := sum_badWeight_mem_le (by linarith) h
    have h2 : ∑ e : BadIdx d, (if e.Valid then (if h ∈ e.supp then 2 * badWeight d e else 0)
        else 0) = 2 * ∑ e : BadIdx d, (if e.Valid ∧ h ∈ e.supp then badWeight d e else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hv : e.Valid <;> by_cases hh : h ∈ e.supp <;> simp [hv, hh]
    rw [h2]
    have hdh : (d h.1 : ℝ) ≤ D := hD h.1
    have e1 : 2 * (d h.1 : ℝ) / (m - 1) ≤ 2 * D / (m - 1) :=
      div_le_div_of_nonneg_right (by linarith) hc1.le
    have e2 : 4 * (d h.1 : ℝ) * Q / ((m - 3) * (m - 1)) ≤ 4 * D * Q / ((m - 3) * (m - 1)) :=
      div_le_div_of_nonneg_right (by nlinarith) (mul_pos hc3 hc1).le
    linarith
  have hnbr : ∀ i : I, ∑ j ∈ G.neighborFinset i, 2 * badWeight d j.1 ≤ 1 / 2 := by
    intro i
    have hterm : ∀ j : I, (if ¬ Disjoint i.1.supp j.1.supp then 2 * badWeight d j.1 else 0) ≤
        ∑ h ∈ i.1.supp, (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) := by
      intro j
      have hnn : ∀ h ∈ i.1.supp, 0 ≤ (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) :=
        fun h _ => by split_ifs <;> linarith [hw0 j.1]
      by_cases hj : Disjoint i.1.supp j.1.supp
      · simp only [hj, not_true_eq_false, ↓reduceIte]
        exact sum_nonneg hnn
      · simp only [hj, not_false_eq_true, ↓reduceIte]
        obtain ⟨h, hi, hjj⟩ := not_disjoint_iff.mp hj
        calc 2 * badWeight d j.1 = (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) := by
              simp [hjj]
          _ ≤ _ := single_le_sum (f := fun h => if h ∈ j.1.supp then 2 * badWeight d j.1 else 0)
              hnn hi
    calc ∑ j ∈ G.neighborFinset i, 2 * badWeight d j.1
        ≤ ∑ j : I, (if ¬ Disjoint i.1.supp j.1.supp then 2 * badWeight d j.1 else 0) := by
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by
            linarith [hw0 j.1])
          rw [SimpleGraph.mem_neighborFinset] at hj
          exact mem_filter.mpr ⟨mem_univ _, hj.2⟩
      _ ≤ ∑ j : I, ∑ h ∈ i.1.supp, (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) :=
          sum_le_sum fun j _ => hterm j
      _ = ∑ h ∈ i.1.supp, ∑ j : I, (if h ∈ j.1.supp then 2 * badWeight d j.1 else 0) := sum_comm
      _ ≤ ∑ _h ∈ i.1.supp, 2 * (2 * D / (m - 1) + 4 * D * Q / ((m - 3) * (m - 1))) :=
          sum_le_sum fun h _ => hper h
      _ ≤ 4 * (2 * (2 * D / (m - 1) + 4 * D * Q / ((m - 3) * (m - 1)))) := by
          rw [sum_const, nsmul_eq_mul]
          have hpos : 0 ≤ 2 * (2 * D / (m - 1) + 4 * D * Q / ((m - 3) * (m - 1))) := by
            have : 0 ≤ 2 * D / (m - 1) := div_nonneg (by linarith) hc1.le
            have : 0 ≤ 4 * D * Q / ((m - 3) * (m - 1)) :=
              div_nonneg (by positivity) (mul_pos hc3 hc1).le
            linarith
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsupp_card i.1) hpos
      _ = 16 * D / (m - 1) + 32 * D * Q / ((m - 3) * (m - 1)) := by ring
      _ ≤ 1 / 2 := hloc
  -- the dependence hypothesis
  have hDep : ∀ (i : I) (S : Finset I), (∀ j ∈ S, j ∉ insert i (G.neighborSet i)) →
      ∑ σ : Matching d, (if σ ∈ i.1.event ∧ ∀ j ∈ S, σ ∉ j.1.event then 1 / N else 0) ≤
        badWeight d i.1 * ∑ σ : Matching d, (if ∀ j ∈ S, σ ∉ j.1.event then 1 / N else 0) := by
    intro i S hS
    have hdisj : ∀ j ∈ S, Disjoint i.1.supp j.1.supp := by
      intro j hj
      have := hS j hj
      rw [Set.mem_insert_iff, not_or] at this
      by_contra hnd
      exact this.2 ((G.mem_neighborSet i j).mpr ⟨Ne.symm this.1, hnd⟩)
    set S' : Finset (BadIdx d) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hAS : ∀ σ : Matching d, (∀ j ∈ S, σ ∉ j.1.event) ↔ ∀ j ∈ S', σ ∉ j.event := by
      intro σ
      constructor
      · intro h j hj
        obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
        exact h j' hj'
      · intro h j hj
        exact h j.1 (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    have hS'disj : ∀ j ∈ S', Disjoint i.1.supp j.supp := by
      intro j hj
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
      exact hdisj j' hj'
    simp_rw [hAS]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (card_event_avoid_le hm i.1 i.2 S' hS'disj) (by positivity)
  -- the local lemma
  have hLLL := lovasz_local_lemma_lopsided_finite
    (fun _ : Matching d => 1 / N) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hNdef]; field_simp)
    (fun i : I => i.1.event) G (fun i => badWeight d i.1) hDep (fun i => 2 * badWeight d i.1)
    (fun i => by linarith [hw0 i.1]) (fun i => by linarith [hwle i.1]) (fun i => by
      have hprod : 1 / 2 ≤ ∏ j ∈ G.neighborFinset i, (1 - 2 * badWeight d j.1) := by
        have := one_sub_sum_le_prod (G.neighborFinset i) (fun j => 2 * badWeight d j.1)
          (fun j _ => by linarith [hw0 j.1]) (fun j _ => by linarith [hwle j.1])
        linarith [hnbr i]
      have := hw0 i.1
      nlinarith)
  -- from avoidance to simple
  have havoid : ∑ σ : Matching d, (if ∀ i : I, σ ∉ i.1.event then 1 / N else 0) ≤
      ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) / N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have hsub2 : (univ.filter fun σ : Matching d => ∀ i : I, σ ∉ i.1.event) ⊆
        univ.filter fun σ : Matching d => IsSimple σ := fun σ hσ =>
      mem_filter.mpr ⟨mem_univ _, isSimple_of_avoid fun e he => (mem_filter.mp hσ).2 ⟨e, he⟩⟩
    exact_mod_cast card_le_card hsub2
  -- the product is bounded below
  have hprodlow : Real.exp (-4 * (Q / (m - 1) + Q ^ 2 / ((m - 3) * (m - 1)))) ≤
      ∏ i : I, (1 - 2 * badWeight d i.1) := by
    have hsum : ∑ i : I, 2 * badWeight d i.1 ≤ 2 * (Q / (m - 1) + Q ^ 2 / ((m - 3) * (m - 1))) := by
      rw [hsub (fun e => 2 * badWeight d e)]
      have := sum_badWeight_le (d := d) (by linarith)
      calc ∑ e : BadIdx d, (if e.Valid then 2 * badWeight d e else 0)
          = 2 * ∑ e : BadIdx d, (if e.Valid then badWeight d e else 0) := by
            rw [mul_sum]; exact sum_congr rfl fun e _ => by split_ifs <;> simp
        _ ≤ _ := by linarith
    calc Real.exp (-4 * (Q / (m - 1) + Q ^ 2 / ((m - 3) * (m - 1))))
        ≤ Real.exp (-2 * ∑ i : I, 2 * badWeight d i.1) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ i : I, Real.exp (-2 * (2 * badWeight d i.1)) := by
          rw [mul_sum, Real.exp_sum]
      _ ≤ ∏ i : I, (1 - 2 * badWeight d i.1) := by
          refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => ?_)
          exact exp_neg_two_mul_le (by linarith [hw0 i.1]) (by linarith [hwle i.1])
  exact hprodlow.trans (hLLL.trans havoid)

/-! ### Under (G1) -/

open Classical in
/-- **The configuration multigraph is simple with probability bounded below.** For each $n$ let
$d_n = (d_{n,1}, \dots, d_{n,n})$ be a sequence of degrees and $X_n = \sum_i d_{n,i}$ its number of
half-edges. Assume (G1): there is a constant $C$ with $\sum_i d_{n,i}^2 \le C n$ for every $n$
(`SquareSumBound`); and assume $X_n / n \to \mu$ with $\mu > 0$. Then there is $c > 0$ such that,
for every large $n$ for which the half-edges of $d_n$ have a perfect matching, at least the
fraction $c$ of the perfect matchings of the half-edges give a simple multigraph: one with no
loop and no two edges joining the same pair of vertices (`IsSimple`).

Source: [S. Janson, *The probability that a random multigraph is simple* (Corollary 1.2(i),
p. 3)][janson2006multigraph], which states that when the number of edges is $\Theta(n)$ the
probability that the configuration multigraph is simple stays away from $0$ if and only if
$\sum_i d_i^2 = O(n)$; this is the "if" direction. The proof here is different from Janson's
method of moments: it applies the lopsided local lemma to the loops and pairs of parallel edges,
the route of [L. Lu and L. A. Székely, *A new asymptotic enumeration technique: the Lovász Local
Lemma* (Section 5.2, Theorem 7, p. 18; Section 5.3, Theorem 9, p. 26)][lu2014enumeration], who
take it for regular degrees (Theorem 7) and for degree sequences whose degrees are all at least
$2$, with average at least $3$ and under growth conditions on the degrees (Theorem 9). -/
theorem eventually_card_simple_ge {d : (n : ℕ) → Fin n → ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hX : Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ) / n) atTop (𝓝 μ))
    (hG1 : SquareSumBound d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ _ : Nonempty (Matching (d n)),
      c ≤ ((univ.filter fun σ : Matching (d n) => IsSimple σ).card : ℝ) /
        Fintype.card (Matching (d n)) := by
  obtain ⟨C, hC⟩ := hG1
  have hC0 : 0 ≤ C := by
    have := hC 1
    have h0 : 0 ≤ ∑ i, (d 1 i : ℝ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    push_cast at this; linarith
  set K0 : ℝ := 4 * C / μ + 16 * C ^ 2 / μ ^ 2
  refine ⟨Real.exp (-4 * K0), Real.exp_pos _, ?_⟩
  have ev1 : ∀ᶠ n : ℕ in atTop, μ / 2 ≤ (Fintype.card (HalfEdge (d n)) : ℝ) / n :=
    hX.eventually (le_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 12 / μ + 65536 * C / μ ^ 2 + 4194304 * C ^ 3 / μ ^ 4 < N0 :=
    exists_nat_gt _
  filter_upwards [ev1, eventually_ge_atTop (max N0 1)] with n h1 h2 hne
  have hn1 : 1 ≤ n := le_of_max_le_right h2
  have hnN : (N0 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left h2
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  set m : ℝ := (Fintype.card (HalfEdge (d n)) : ℝ)
  set Q : ℝ := ∑ i, (d n i : ℝ) ^ 2
  have hQ : Q ≤ C * n := hC n
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have hm2 : μ / 2 * n ≤ m := by rwa [le_div_iff₀ hn] at h1
  have hμn : 12 ≤ μ * n := by
    have : 12 / μ < n := by
      have : 0 ≤ 65536 * C / μ ^ 2 + 4194304 * C ^ 3 / μ ^ 4 := by positivity
      linarith
    rw [div_lt_iff₀ hμ, mul_comm] at this
    exact this.le
  have hm3 : μ / 4 * n ≤ m - 3 := by nlinarith
  have hm1 : μ / 4 * n ≤ m - 1 := by linarith
  have hm5 : (5 : ℝ) ≤ m := by nlinarith
  have hq4 : 0 < μ / 4 * n := by positivity
  set D : ℝ := Real.sqrt Q
  have hD : ∀ i, (d n i : ℝ) ≤ D := fun i => by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hQ0]
    exact single_le_sum (f := fun i => (d n i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = Q := Real.sq_sqrt hQ0
  -- the local condition
  have hloc : 16 * D / (m - 1) + 32 * D * Q / ((m - 3) * (m - 1)) ≤ 1 / 2 := by
    have hA : 16 * D / (m - 1) ≤ 1 / 4 := by
      have hsq : (16 * D / (m - 1)) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos (by linarith) 2)]
        have h65 : 65536 * C / μ ^ 2 < n := by
          have : 0 ≤ 12 / μ + 4194304 * C ^ 3 / μ ^ 4 := by positivity
          linarith
        rw [div_lt_iff₀ (by positivity)] at h65
        have hm1sq : (μ / 4 * n) ^ 2 ≤ (m - 1) ^ 2 := pow_le_pow_left₀ hq4.le hm1 2
        nlinarith
      exact (pow_le_pow_iff_left₀ (div_nonneg (by positivity) (by linarith)) (by norm_num)
        two_ne_zero).mp hsq
    have hB : 32 * D * Q / ((m - 3) * (m - 1)) ≤ 1 / 4 := by
      have hsq : (32 * D * Q / ((m - 3) * (m - 1))) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos (mul_pos (by linarith) (by linarith)) 2)]
        have h41 : 4194304 * C ^ 3 / μ ^ 4 < n := by
          have : 0 ≤ 12 / μ + 65536 * C / μ ^ 2 := by positivity
          linarith
        rw [div_lt_iff₀ (by positivity)] at h41
        have hprod : (μ / 4 * n) ^ 2 ≤ (m - 3) * (m - 1) :=
          (sq (μ / 4 * n)).trans_le (mul_le_mul hm3 hm1 hq4.le (by linarith))
        have hprodsq : ((μ / 4 * n) ^ 2) ^ 2 ≤ ((m - 3) * (m - 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hprod 2
        have hQ2 : Q ^ 2 ≤ (C * n) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
        have : (32 * D * Q) ^ 2 = 1024 * Q ^ 3 := by rw [mul_pow, mul_pow, hD2]; ring
        rw [this]
        have hQ3 : Q ^ 3 ≤ (C * n) ^ 3 := pow_le_pow_left₀ hQ0 hQ 3
        have step2 : 1024 * (C * n) ^ 3 ≤ (1 / 4) ^ 2 * ((μ / 4 * n) ^ 2) ^ 2 := by
          have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
          have := mul_le_mul_of_nonneg_right h41.le hn3
          nlinarith [this]
        have step3 : (1 / 4) ^ 2 * ((μ / 4 * n) ^ 2) ^ 2 ≤ (1 / 4) ^ 2 * ((m - 3) * (m - 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hprodsq (by norm_num)
        linarith
      exact (pow_le_pow_iff_left₀ (div_nonneg (by positivity)
        (mul_pos (by linarith) (by linarith)).le) (by norm_num) two_ne_zero).mp hsq
    linarith
  have hmain := card_simple_ge hm5 hD hloc
  refine le_trans (Real.exp_le_exp.mpr ?_) hmain
  have hK1 : Q / (m - 1) ≤ 4 * C / μ := by
    rw [div_le_div_iff₀ (by linarith) hμ]
    nlinarith
  have hK2 : Q ^ 2 / ((m - 3) * (m - 1)) ≤ 16 * C ^ 2 / μ ^ 2 := by
    have hprod : (μ / 4 * n) ^ 2 ≤ (m - 3) * (m - 1) :=
      (sq (μ / 4 * n)).trans_le (mul_le_mul hm3 hm1 hq4.le (by linarith))
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
    have hQ2 : Q ^ 2 ≤ (C * n) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
    nlinarith
  linarith

/-! ### From the multigraph to the simple graph -/

open Classical in
private theorem sum_simple_div_le [Nonempty (Matching d)] (f : Matching d → ℝ) (hf : ∀ σ, 0 ≤ f σ)
    {c : ℝ} (hc : 0 < c)
    (hs : c ≤ ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) /
      Fintype.card (Matching d)) :
    (∑ σ : Matching d, if IsSimple σ then f σ else 0) /
        ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) ≤
      (∑ σ : Matching d, f σ) / Fintype.card (Matching d) / c := by
  have hN : (0 : ℝ) < Fintype.card (Matching d) := by exact_mod_cast Fintype.card_pos
  have hcard : c * Fintype.card (Matching d) ≤
      ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) := by
    rwa [le_div_iff₀ hN] at hs
  have hspos : (0 : ℝ) < (univ.filter fun σ : Matching d => IsSimple σ).card :=
    lt_of_lt_of_le (mul_pos hc hN) hcard
  have hnum0 : 0 ≤ ∑ σ : Matching d, f σ := sum_nonneg fun σ _ => hf σ
  have hle : (∑ σ : Matching d, if IsSimple σ then f σ else 0) ≤ ∑ σ : Matching d, f σ :=
    sum_le_sum fun σ _ => by split_ifs <;> simp [hf σ]
  calc (∑ σ : Matching d, if IsSimple σ then f σ else 0) /
        ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ)
      ≤ (∑ σ : Matching d, f σ) / ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) :=
        div_le_div_of_nonneg_right hle hspos.le
    _ ≤ (∑ σ : Matching d, f σ) / (c * Fintype.card (Matching d)) :=
        div_le_div_of_nonneg_left hnum0 (mul_pos hc hN) hcard
    _ = (∑ σ : Matching d, f σ) / Fintype.card (Matching d) / c := by rw [div_div, mul_comm]

open ProbabilityTheory Classical in
/-- **From the multigraph to the simple graph.** Let `d` be a degree sequence, `β, ρ` real numbers,
`x₀` initial vertex states, `E` a property of epidemic paths and `c > 0`. If, whenever the
half-edges of `d` have a perfect matching, at least the fraction `c` of the perfect matchings give
a simple multigraph, then the probability of `E` on the uniform simple graph (`simple = true`) is
at most its probability on the configuration multigraph (`simple = false`) divided by `c`. (`hQ`
records that each epidemic rate matrix is a rate matrix.)

Source: derived here. -/
theorem epidemicProb_true_le {β ρ : ℝ}
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (E : (NNReal → Fin n → Fin 3) → Prop) {c : ℝ} (hc : 0 < c)
    (hsimp : ∀ _ : Nonempty (Matching d), c ≤
      ((univ.filter fun σ : Matching d => IsSimple σ).card : ℝ) / Fintype.card (Matching d)) :
    epidemicProb d true β ρ hQ x₀ E ≤ epidemicProb d false β ρ hQ x₀ E / c := by
  by_cases hne : Nonempty (Matching d)
  · unfold epidemicProb
    simp only [true_implies, Bool.false_eq_true, false_implies, ite_true]
    rw [show (univ.filter fun _ : Matching d => True) = univ from
      filter_true_of_mem fun _ _ => trivial, card_univ]
    exact sum_simple_div_le _ (fun σ => MeasureTheory.measureReal_nonneg) hc (hsimp hne)
  · have hempty : IsEmpty (Matching d) := not_nonempty_iff.mp hne
    have : epidemicProb d true β ρ hQ x₀ E = 0 := by unfold epidemicProb; simp
    rw [this]
    exact div_nonneg (epidemicProb_nonneg _ _ _ _ _ _ _) hc.le

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
