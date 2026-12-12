/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finsupp.Lex

/-!
# Nonvanishing of a polynomial on a grid from its lex-leading monomial

Let `f` be a multivariate polynomial over a domain whose lexicographically largest monomial is `x^d`,
and let `S i` be finite sets with `d i < |S i|`. Then `f` is nonzero on at least `∏ i, (|S i| - d i)`
points of the grid `∏ i, S i`. This is a quantitative form of the Combinatorial Nullstellensatz.

## Main declarations

* `MvPolynomial.prod_card_sub_le_card_filter_eval_ne_zero`
-/

@[expose] public section

open MvPolynomial Polynomial Finset Fintype

namespace MvPolynomial

/-- If `x^d` is the lex-largest monomial of `f` and `d i < |S i|`, then `f` does not vanish on at least
`∏ i, (|S i| - d i)` points of the grid `∏ i, S i`. -/
theorem prod_card_sub_le_card_filter_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R]
    {n : ℕ} (f : MvPolynomial (Fin n) R)
    (d : Fin n →₀ ℕ)
    (hd_mem : d ∈ f.support)
    (hd_lex : ∀ m ∈ f.support, toLex m ≤ toLex d)
    (S : Fin n → Finset R)
    (hS : ∀ i, d i < (S i).card) :
    ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x f ≠ 0)).card ≥
      ∏ i : Fin n, ((S i).card - d i) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    have hf_ne : f ≠ 0 := by intro h; subst h; simp at hd_mem
    have heval : ∀ x : Fin 0 → R, MvPolynomial.eval x f ≠ 0 := by
      intro x
      rw [eq_C_of_isEmpty f, MvPolynomial.eval_C]
      intro h
      exact hf_ne (by rw [eq_C_of_isEmpty f, h, map_zero])
    have hmem : (Fin.elim0 : Fin 0 → R) ∈
        (Fintype.piFinset S).filter (fun x => MvPolynomial.eval x f ≠ 0) := by
      rw [Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i), heval _⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hmem⟩)
  | succ m ih =>
    set g := finSuccEquiv R m f with hg_def
    have hf_ne : f ≠ 0 := by intro h; subst h; simp at hd_mem
    have hg_ne : g ≠ 0 := by
      rwa [hg_def, Ne, EmbeddingLike.map_eq_zero_iff]
    have hd0_max : ∀ m' ∈ f.support, m' 0 ≤ d 0 := by
      intro m' hm'
      by_contra h
      push Not at h
      have hlt : toLex d < toLex m' := by
        rw [Finsupp.Lex.lt_iff]
        exact ⟨0, fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j)), h⟩
      exact not_lt.mpr (hd_lex m' hm') hlt
    have hnd : g.natDegree = d 0 := by
      rw [natDegree_finSuccEquiv]
      apply le_antisymm
      · rw [degreeOf_eq_sup]
        exact Finset.sup_le (fun m' hm' => hd0_max m' hm')
      · rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun (m' : Fin (m + 1) →₀ ℕ) => m' 0) hd_mem
    have hlc_eq : g.leadingCoeff = g.coeff (d 0) := by
      rw [Polynomial.leadingCoeff, hnd]
    have htail_mem : Finsupp.tail d ∈ g.leadingCoeff.support := by
      rw [hlc_eq, mem_support_coeff_finSuccEquiv]
      rw [show Finsupp.cons (d 0) (Finsupp.tail d) = d from Finsupp.cons_tail d]
      exact hd_mem
    have htail_lex : ∀ m' ∈ g.leadingCoeff.support,
        toLex m' ≤ toLex (Finsupp.tail d) := by
      intro m' hm'
      rw [hlc_eq, mem_support_coeff_finSuccEquiv] at hm'
      by_contra h
      push Not at h
      have hlt : toLex d < toLex (Finsupp.cons (d 0) m') := by
        rw [Finsupp.Lex.lt_iff] at h ⊢
        simp only [ofLex_toLex] at h ⊢
        obtain ⟨j, hj_eq, hj_lt⟩ := h
        refine ⟨j.succ, fun k hk => ?_, ?_⟩
        · induction k using Fin.cases with
          | zero =>
            rw [Finsupp.cons_zero]
          | succ k' =>
            have hk' : k' < j := by
              exact Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hk))
            rw [Finsupp.cons_succ, ← Finsupp.tail_apply k' d]
            exact hj_eq k' hk'
        · rw [Finsupp.cons_succ, ← Finsupp.tail_apply j d]
          exact hj_lt
      exact not_lt.mpr (hd_lex _ hm') hlt
    have hS_tail : ∀ i : Fin m, (Finsupp.tail d) i < (S (Fin.succ i)).card := by
      intro i
      rw [Finsupp.tail_apply]
      exact hS i.succ
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    set good_tails := (Fintype.piFinset (fun i : Fin m => S (Fin.succ i))).filter
      (fun y => MvPolynomial.eval y g.leadingCoeff ≠ 0) with hgt_def
    have hgt_card : good_tails.card ≥
        ∏ i : Fin m, ((S (Fin.succ i)).card - (Finsupp.tail d) i) :=
      ih g.leadingCoeff (Finsupp.tail d) htail_mem htail_lex
        (fun i => S (Fin.succ i)) hS_tail
    have hcons_inj : ∀ y : Fin m → R,
        Function.Injective (fun (s : R) => (Fin.cons s y : Fin (m + 1) → R)) := by
      intro y s₁ s₂ h
      have := congr_fun h 0
      simp only [Fin.cons_zero] at this
      exact this
    have hfiber_card : ∀ y ∈ good_tails, ((S 0).filter
        (fun s => Polynomial.eval s (Polynomial.map (MvPolynomial.eval y) g) ≠ 0)).card
        ≥ (S 0).card - d 0 := by
      intro y hy
      have hy_lc : MvPolynomial.eval y g.leadingCoeff ≠ 0 :=
        (Finset.mem_filter.mp hy).2
      set py := Polynomial.map (MvPolynomial.eval y) g with hpy_def
      have hpy_deg : py.natDegree = d 0 := by
        rw [hpy_def, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hy_lc, hnd]
      have hpy_ne : py ≠ 0 := by
        intro h
        apply hy_lc
        have h1 : py.coeff g.natDegree = 0 := by rw [h]; simp
        rw [hpy_def, Polynomial.coeff_map] at h1
        exact h1
      have hroots : ((S 0).filter (fun s => Polynomial.eval s py = 0)).card ≤ d 0 := by
        calc ((S 0).filter (fun s => Polynomial.eval s py = 0)).card
            ≤ py.roots.toFinset.card := by
              apply Finset.card_le_card
              intro s hs
              simp only [Finset.mem_filter] at hs
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne]
              exact hs.2
          _ ≤ Multiset.card py.roots := Multiset.toFinset_card_le _
          _ ≤ py.natDegree := Polynomial.card_roots' py
          _ = d 0 := hpy_deg
      suffices hsuff : ((S 0).filter (fun s => Polynomial.eval s py ≠ 0)).card
          ≥ (S 0).card - d 0 by exact hsuff
      have hne_eq_sdiff : (S 0).filter (fun s => Polynomial.eval s py ≠ 0) =
          (S 0) \ ((S 0).filter (fun s => Polynomial.eval s py = 0)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_sdiff, ne_eq]
        tauto
      rw [hne_eq_sdiff, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      omega
    let fiber := fun (y : Fin m → R) => ((S 0).filter
      (fun s => Polynomial.eval s (Polynomial.map (MvPolynomial.eval y) g) ≠ 0))
    let T := good_tails.biUnion
      (fun y => (fiber y).image (fun (s : R) => (Fin.cons s y : Fin (m + 1) → R)))
    have hT_sub : T ⊆ (Fintype.piFinset S).filter (fun x => MvPolynomial.eval x f ≠ 0) := by
      intro x hx
      simp only [T, fiber, Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨y, hy, s, hs, rfl⟩ := hx
      have hy_mem : y ∈ Fintype.piFinset (fun i : Fin m => S (Fin.succ i)) :=
        (Finset.mem_filter.mp hy).1
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Finset.mem_filter.mp hs).1
        · exact (Fintype.mem_piFinset.mp hy_mem) j
      · rw [show MvPolynomial.eval (Fin.cons s y) f =
            Polynomial.eval s (Polynomial.map (MvPolynomial.eval y) g) from
            eval_eq_eval_mv_eval' y s f]
        exact (Finset.mem_filter.mp hs).2
    have hT_disj : (good_tails : Set (Fin m → R)).PairwiseDisjoint
        (fun y => (fiber y).image (fun (s : R) => (Fin.cons s y : Fin (m + 1) → R))) := by
      intro y₁ _ y₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      obtain ⟨s₁, _, hs₁⟩ := Finset.mem_image.mp hx₁
      obtain ⟨s₂, _, hs₂⟩ := Finset.mem_image.mp hx₂
      have heq : (Fin.cons s₁ y₁ : Fin (m + 1) → R) = Fin.cons s₂ y₂ :=
        hs₁.trans hs₂.symm
      funext i
      have := congr_fun heq i.succ
      simp only [Fin.cons_succ] at this
      exact this
    have hT_card : T.card = ∑ y ∈ good_tails, (fiber y).card := by
      have h1 := Finset.card_biUnion hT_disj
      rw [h1]
      congr 1; ext y
      exact Finset.card_image_of_injective _ (hcons_inj y)
    calc ((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x f ≠ 0)).card
        ≥ T.card := Finset.card_le_card hT_sub
      _ = ∑ y ∈ good_tails, (fiber y).card := hT_card
      _ ≥ ∑ _y ∈ good_tails, ((S 0).card - d 0) := by
          apply Finset.sum_le_sum
          intro y hy
          exact hfiber_card y hy
      _ = good_tails.card * ((S 0).card - d 0) :=
          Finset.sum_const_nat (fun _ _ => rfl)
      _ ≥ (∏ i : Fin m, ((S (Fin.succ i)).card - (Finsupp.tail d) i)) *
          ((S 0).card - d 0) := Nat.mul_le_mul_right _ hgt_card
      _ = ∏ i : Fin (m + 1), ((S i).card - d i) := by
          symm
          rw [Fin.prod_univ_succ]
          simp_rw [Finsupp.tail_apply]
          ring

end MvPolynomial
