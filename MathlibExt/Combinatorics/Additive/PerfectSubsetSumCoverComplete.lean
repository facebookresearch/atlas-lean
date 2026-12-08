/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Combinatorics.Additive.PerfectCoverCoordinateOrders
public import MathlibExt.Combinatorics.Additive.PerfectCoverZModTwoPowerCount
public import MathlibExt.Combinatorics.Additive.PerfectCoverPrescribedOddCoordinates
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverErase
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverInit
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple
public import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsOrderTwo
public import MathlibExt.Combinatorics.Additive.PerfectCoverEvenTail
public import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Perfect subset-sum covers of abelian 2-groups (complete)

Proves the four remaining results from John Greene and Clayton Higgins, *Maximal Subset Sums
in a Group of Order a Power of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8:

* `count_zmod_two_pow_prod_recurrence` (Theorem 3): recurrence and polynomial formula for
  `count (ZMod (2 ^ m) × ZMod (2 ^ n))` with `m ≥ n ≥ 1` (and polynomial for all `n ≥ 0`).
* `count_elementary_prod_zmod_two_pow` (Theorem 4): elementary abelian cover count, recurrence,
  and polynomial formula for `count ((Fin m → ZMod 2) × ZMod (2 ^ n))`.
* `count_zmod_two_pow_prod_small_special` (Corollary 25): explicit closed formulas for
  `ZMod (2 ^ n) × ZMod 2` (`n ≥ 0`), `ZMod (2 ^ n) × ZMod 4` (`n ≥ 1`), and
  `ZMod (2 ^ n) × ZMod 8` (`n ≥ 2`).
* `count_elementary_two_three_prod_zmod` (Corollary 26): explicit closed formulas for
  `(Fin 2 → ZMod 2) × ZMod (2 ^ n)` and `(Fin 3 → ZMod 2) × ZMod (2 ^ n)` (`n ≥ 0`).
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open PerfectSubsetSumCover

/-! ### Common helpers: equivalences, cardinalities, and discrete polynomial antiderivatives -/

private theorem count_addEquiv {G K : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] (e : G ≃+ K) : count G = count K := by
  unfold count
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr e.toEquiv) ?_)
  intro S
  rw [Equiv.finsetCongr_apply]
  have h (x : G) :
      coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : K)) (e x) =
        coverCount (fun y : S => (y : G)) x := by
    rw [← coverCount_reindex (S.equivMap e.toEquiv.toEmbedding)]
    unfold coverCount
    congr 1
    apply Finset.filter_congr
    intro I _
    change (∑ i ∈ I, e (i : G)) = e x ↔ (∑ i ∈ I, (i : G)) = x
    rw [← map_sum, e.injective.eq_iff]
  change (∀ x : G, coverCount (fun y : S => (y : G)) x = 1) ↔
    ∀ x : K, coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : K)) x = 1
  constructor
  · intro hS x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (h y).trans (hS y)
  · intro hS x
    exact (h x).symm.trans (hS (e x))

private theorem card_of_isPerfectCover {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G} (hS : IsPerfectCover S) :
    S.card = n := by
  classical
  apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
  calc
    2 ^ S.card = (Finset.univ : Finset (Finset S)).card := by simp
    _ = ∑ x : G, coverCount (fun i : S => (i : G)) x :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = 2 ^ n := by
      simp [show ∀ x, coverCount (fun i : S => (i : G)) x = 1 from hS, hG]

private theorem isPerfectCover_iff_inj_of_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G} (hcard : S.card = n) :
    IsPerfectCover S ↔ Function.Injective (fun I : Finset S => ∑ i ∈ I, (i : G)) := by
  classical
  have hcard_eq : Fintype.card (Finset S) = Fintype.card G := by
    rw [Fintype.card_finset, Fintype.card_coe, hcard, hG]
  constructor
  · intro hS I J hIJ
    have hle : (Finset.univ.filter fun U : Finset S => ∑ i ∈ U, (i : G) = ∑ i ∈ I, (i : G)).card ≤
        1 := (hS _).le
    exact (Finset.card_le_one_iff.mp hle) (by simp) (by simp [hIJ])
  · intro hinj g
    have hbij : Function.Bijective (fun I : Finset S => ∑ i ∈ I, (i : G)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩
    obtain ⟨I, hI⟩ := hbij.2 g
    have hfilt : (Finset.univ.filter fun U : Finset S => ∑ i ∈ U, (i : G) = g) = {I} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj (h.trans hI.symm), fun h => h ▸ hI⟩
    simp [coverCount, hfilt]

private theorem isPerfectCover_iff_card_and_inj {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G} :
    IsPerfectCover S ↔
      S.card = n ∧ Function.Injective (fun I : Finset S => ∑ i ∈ I, (i : G)) := by
  constructor
  · intro hS
    have hc := card_of_isPerfectCover hG hS
    exact ⟨hc, (isPerfectCover_iff_inj_of_card hG hc).mp hS⟩
  · rintro ⟨hc, hinj⟩
    exact (isPerfectCover_iff_inj_of_card hG hc).mpr hinj

/-- Discrete antiderivative of a rational polynomial with respect to backward difference
`Q(X) - Q(X - 1) = R(X)`. -/
private theorem exists_poly_backward_diff (R : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ,
      Q - Q.comp (Polynomial.X - 1) = R ∧
      (R ≠ 0 → Q.natDegree = R.natDegree + 1) ∧
      (R = 0 → Q = 0) := by
  induction hd : R.natDegree using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    by_cases hR0 : R = 0
    · exact ⟨0, by simp [hR0], fun h => (h hR0).elim, fun _ => rfl⟩
    · let c : ℚ := R.leadingCoeff / ((d + 1 : ℕ) : ℚ)
      let P : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ (d + 1)
      have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
      have hP_deg : P.natDegree = d + 1 := by
        simp [P, Polynomial.natDegree_C_mul_X_pow (d + 1) c hc0]
      have hsub_deg : (P - P.comp (Polynomial.X - 1)).natDegree ≤ d ∧
          (P - P.comp (Polynomial.X - 1)).coeff d = R.leadingCoeff := by
        have hcomp : P.comp (Polynomial.X - 1) =
            Polynomial.C c * (Polynomial.X - 1) ^ (d + 1) := by
          simp [P, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
        have hexp : (Polynomial.X - (1 : Polynomial ℚ)) ^ (d + 1) =
            ∑ i ∈ Finset.range (d + 2),
              Polynomial.C (((d + 1).choose i : ℚ) * (-1) ^ (d + 1 - i)) *
                Polynomial.X ^ i := by
          rw [sub_eq_add_neg, add_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp, ← map_pow,
            show ((d + 1).choose i : Polynomial ℚ) = Polynomial.C ((d + 1).choose i : ℚ) by simp,
            map_mul]
          ring
        have hdiff_eq : P - P.comp (Polynomial.X - 1) =
            -∑ i ∈ Finset.range (d + 1),
              Polynomial.C (c * ((d + 1).choose i : ℚ) * (-1) ^ (d + 1 - i)) *
                Polynomial.X ^ i := by
          rw [hcomp, hexp, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, map_one,
            one_mul, P]
          have hsum_eq : ∑ i ∈ Finset.range (d + 1),
              Polynomial.C c *
                (Polynomial.C (((d + 1).choose i : ℚ) * (-1) ^ (d + 1 - i)) *
                  Polynomial.X ^ i) =
              ∑ i ∈ Finset.range (d + 1),
                Polynomial.C (c * ((d + 1).choose i : ℚ) * (-1) ^ (d + 1 - i)) *
                  Polynomial.X ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, ← map_mul, mul_assoc]
          rw [mul_add, Finset.mul_sum, hsum_eq]
          ring
        rw [hdiff_eq]
        constructor
        · rw [Polynomial.natDegree_neg]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le d, fun i hi => ?_⟩
          have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hi'
        · rw [Polynomial.coeff_neg]
          change -(Polynomial.lcoeff ℚ d (∑ i ∈ Finset.range (d + 1),
            Polynomial.C (c * ((d + 1).choose i : ℚ) * (-1) ^ (d + 1 - i)) *
              Polynomial.X ^ i)) = R.leadingCoeff
          rw [map_sum, Finset.sum_eq_single d]
          · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
              show d + 1 - d = 1 by omega, pow_one, Nat.choose_succ_self_right, c]
            have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
            field_simp [hd1]
          · intro i hi hid
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_right_iff.mpr fun h => (hid h.symm).elim
          · intro hd_mem; exact (hd_mem (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
      let R' := R - (P - P.comp (Polynomial.X - 1))
      by_cases hR'0 : R' = 0
      · have hPR : P - P.comp (Polynomial.X - 1) = R := (sub_eq_zero.mp hR'0).symm
        exact ⟨P, hPR, fun _ => hP_deg, fun h => (hR0 h).elim⟩
      · have hR'_deg : R'.natDegree < d := by
          apply lt_of_le_of_ne
          · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hd.le hsub_deg.1)
          · intro heq
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hR'0
            rw [Polynomial.leadingCoeff, heq] at hlc
            have hc0' : R'.coeff d = 0 := by
              simp only [R', Polynomial.coeff_sub, hsub_deg.2]
              rw [← hd, ← Polynomial.leadingCoeff, sub_self]
            exact hlc hc0'
        obtain ⟨Q', hQ'_diff, hQ'_deg, _⟩ := ih R'.natDegree hR'_deg R' rfl
        refine ⟨P + Q', ?_, fun _ => ?_, fun h => (hR0 h).elim⟩
        · have h1 : (P + Q') - (P + Q').comp (Polynomial.X - 1) =
              (P - P.comp (Polynomial.X - 1)) + (Q' - Q'.comp (Polynomial.X - 1)) := by
            rw [Polynomial.add_comp]; ring
          rw [h1, hQ'_diff]
          simp [R']
        · have hlt : Q'.natDegree < P.natDegree := by
            rw [hQ'_deg hR'0, hP_deg]; omega
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hP_deg]

/-! ### Part 1: Lifting perfect covers through surjective homomorphisms with a covered kernel -/

/-- If `φ : G →+ Q` is surjective, `A ⊆ G` is a perfect cover of `φ.ker`, and `Fintype.card Q =
2 ^ k`, then the number of perfect covers `S` of `G` containing `A` is
`(Fintype.card φ.ker) ^ k * count Q`. -/
private theorem card_perfectCover_superset_of_surjective {G Q : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G]
    [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    (φ : G →+ Q) (hφ : Function.Surjective φ)
    {k : ℕ} (hQ : Fintype.card Q = 2 ^ k)
    (A : Finset G) (hA_ker : ∀ a ∈ A, φ a = 0)
    (hA_cov : ∀ h ∈ φ.ker, (Finset.univ.filter fun I : Finset A => ∑ a ∈ I, (a : G) = h).card = 1) :
    Nat.card {S : Finset G // IsPerfectCover S ∧ A ⊆ S} =
      (Fintype.card φ.ker) ^ k * count Q := by
  classical
  have hker_card : Fintype.card φ.ker = 2 ^ A.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun I : Finset A => (⟨∑ a ∈ I, (a : G),
        φ.ker.sum_mem fun a _ => hA_ker a.1 a.2⟩ : φ.ker))
      (s := (Finset.univ : Finset (Finset A)))
      (t := (Finset.univ : Finset φ.ker)) (fun _ _ => Finset.mem_univ _)
    have hlhs : (Finset.univ : Finset (Finset A)).card = 2 ^ A.card := by simp
    have hrhs : ∑ h : φ.ker,
        (Finset.univ.filter fun I : Finset A =>
          (⟨∑ a ∈ I, (a : G), φ.ker.sum_mem fun a _ => hA_ker a.1 a.2⟩ : φ.ker) = h).card =
        Fintype.card φ.ker := by
      have heach (h : φ.ker) :
          (Finset.univ.filter fun I : Finset A =>
            (⟨∑ a ∈ I, (a : G), φ.ker.sum_mem fun a _ => hA_ker a.1 a.2⟩ : φ.ker) = h).card =
              1 := by
        convert hA_cov h.1 h.2 using 2
        ext I; simp [Subtype.ext_iff]
      simp [heach]
    omega
  have hG_card : Fintype.card G = 2 ^ (A.card + k) := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    have h2 : φ.ker.index = Fintype.card Q := by
      rw [← Nat.card_eq_fintype_card,
        ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv]
      exact AddSubgroup.index_eq_card φ.ker
    rw [h2, hQ, Nat.card_eq_fintype_card, hker_card, ← pow_add] at h1
    rw [← Nat.card_eq_fintype_card, ← h1]
  have hA_inj : Function.Injective fun I : Finset A => ∑ a ∈ I, (a : G) := by
    intro I J hIJ
    have hmem : ∑ a ∈ I, (a : G) ∈ φ.ker := φ.ker.sum_mem fun a _ => hA_ker a.1 a.2
    have hle : (Finset.univ.filter fun U : Finset A =>
        ∑ a ∈ U, (a : G) = ∑ a ∈ I, (a : G)).card ≤ 1 := (hA_cov _ hmem).le
    exact (Finset.card_le_one_iff.mp hle) (by simp) (by simp [hIJ])
  have hA_surj : ∀ h ∈ φ.ker, ∃ I : Finset A, ∑ a ∈ I, (a : G) = h := by
    intro h hh
    have hpos : 0 < (Finset.univ.filter fun I : Finset A => ∑ a ∈ I, (a : G) = h).card := by
      rw [hA_cov h hh]; exact Nat.one_pos
    obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
    exact ⟨I, (Finset.mem_filter.mp hI).2⟩
  -- Equivalence with pairs (T : perfect cover of Q, section f : T → G with φ (f t) = t).
  let PType := Σ T : {T : Finset Q // IsPerfectCover T}, {f : T.1 → G // ∀ t : T.1, φ (f t) = t.1}
  have hfwd : ∀ S : {S : Finset G // IsPerfectCover S ∧ A ⊆ S},
      IsPerfectCover ((S.1 \ A).image φ) ∧
      Set.InjOn φ (S.1 \ A : Finset G) := by
    rintro ⟨S, hS, hAS⟩
    let D : Finset G := S \ A
    have hScard : S.card = A.card + k := card_of_isPerfectCover hG_card hS
    have hS_inj : Function.Injective fun I : Finset S => ∑ x ∈ I, (x : G) :=
      (isPerfectCover_iff_inj_of_card hG_card hScard).mp hS
    have hdiff_card : D.card = k := by
      simp only [D, Finset.card_sdiff_of_subset hAS]; omega
    -- First show subset sums of D = S \ A have distinct images under φ.
    have hφ_sum_inj : Function.Injective fun I : Finset D => ∑ x ∈ I, φ x.1 := by
      intro I J hIJ
      have hker : (∑ x ∈ I, (x : G)) - (∑ x ∈ J, (x : G)) ∈ φ.ker := by
        dsimp only at hIJ
        change φ ((∑ x ∈ I, (x : G)) - (∑ x ∈ J, (x : G))) = 0
        rw [map_sub, map_sum, map_sum, hIJ, sub_self]
      obtain ⟨U, hU⟩ := hA_surj _ hker
      -- Rewrite ∑_{I} x = ∑_{J} x + ∑_{U} a, with I, J disjoint from A.
      let I' : Finset S := I.map ⟨fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      let J' : Finset S := J.map ⟨fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      let U' : Finset S := U.map ⟨fun a => ⟨a.1, hAS a.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      have hdisj : Disjoint J' U' := by
        rw [Finset.disjoint_left]
        intro x hxJ hxU
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxJ
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hxU
        have hya : y.1 = a.1 := congrArg Subtype.val ha.symm
        exact (Finset.mem_sdiff.mp y.2).2 (hya ▸ a.2)
      have hsum_eq : ∑ x ∈ I', (x : G) = ∑ x ∈ J' ∪ U', (x : G) := by
        rw [Finset.sum_union hdisj]
        simp only [I', J', U', Finset.sum_map]
        change ∑ x ∈ I, (x : G) = (∑ x ∈ J, (x : G)) + ∑ a ∈ U, (a : G)
        rw [hU]; abel
      have heq : I' = J' ∪ U' := hS_inj hsum_eq
      ext ⟨x, hx⟩
      have hx_notA : (⟨x, (Finset.mem_sdiff.mp hx).1⟩ : S) ∉ U' := by
        intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        have hax : a.1 = x := Subtype.mk.inj ha
        exact (Finset.mem_sdiff.mp hx).2 (hax ▸ a.2)
      have hmem_I : (⟨x, hx⟩ : D) ∈ I ↔ (⟨x, (Finset.mem_sdiff.mp hx).1⟩ : S) ∈ I' := by
        simp only [I', Finset.mem_map]
        exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hy, hyx⟩ => by
          have : y = ⟨x, hx⟩ := Subtype.ext (Subtype.mk.inj hyx); rwa [← this]⟩
      have hmem_J : (⟨x, hx⟩ : D) ∈ J ↔ (⟨x, (Finset.mem_sdiff.mp hx).1⟩ : S) ∈ J' := by
        simp only [J', Finset.mem_map]
        exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hy, hyx⟩ => by
          have : y = ⟨x, hx⟩ := Subtype.ext (Subtype.mk.inj hyx); rwa [← this]⟩
      rw [hmem_I, hmem_J, heq, Finset.mem_union]
      simp [hx_notA]
    have hinjOn : Set.InjOn φ (D : Finset G) := by
      intro x hx y hy hxy
      have hx' : x ∈ D := hx
      have hy' : y ∈ D := hy
      have h1 : ∑ z ∈ ({⟨x, hx'⟩} : Finset D), φ z.1 =
          ∑ z ∈ ({⟨y, hy'⟩} : Finset D), φ z.1 := by simpa using hxy
      have h2 := hφ_sum_inj h1
      have h3 : (⟨x, hx'⟩ : D) = ⟨y, hy'⟩ := Finset.singleton_injective h2
      exact Subtype.mk.inj h3
    have himg_card : (D.image φ).card = k := by
      rw [Finset.card_image_of_injOn hinjOn, hdiff_card]
    refine ⟨(isPerfectCover_iff_inj_of_card hQ himg_card).mpr ?_, hinjOn⟩
    -- Transport injectivity from Finset D to Finset (D.image φ).
    let e : D ≃ (D.image φ) :=
      Equiv.ofBijective
        (fun x => ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩)
        ⟨fun x y h => Subtype.ext (hinjOn x.2 y.2 (congrArg Subtype.val h)),
         fun y => by
           obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
           exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    intro I J hIJ
    have hpre : ∑ x ∈ I.map e.symm.toEmbedding, φ x.1 =
        ∑ x ∈ J.map e.symm.toEmbedding, φ x.1 := by
      simp only [Finset.sum_map, Equiv.coe_toEmbedding]
      have hfe (y : D.image φ) : φ (e.symm y).1 = y.1 :=
        congrArg Subtype.val (e.apply_symm_apply y)
      simpa [hfe] using hIJ
    have heq := hφ_sum_inj hpre
    exact Finset.map_injective e.symm.toEmbedding heq
  have hbwd : ∀ p : PType,
      IsPerfectCover (A ∪ Finset.univ.image (fun t : p.1.1 => p.2.1 t)) ∧
      A ⊆ A ∪ Finset.univ.image (fun t : p.1.1 => p.2.1 t) := by
    rintro ⟨⟨T, hT⟩, ⟨f, hf⟩⟩
    have hTcard : T.card = k := card_of_isPerfectCover hQ hT
    have hT_inj : Function.Injective fun I : Finset T => ∑ t ∈ I, (t : Q) :=
      (isPerfectCover_iff_inj_of_card hQ hTcard).mp hT
    have hf_inj : Function.Injective f := fun t₁ t₂ h =>
      Subtype.ext ((hf t₁).symm.trans ((congrArg φ h).trans (hf t₂)))
    have h0_not_T : (0 : Q) ∉ T := by
      intro h0
      have h1 : ∑ t ∈ ({⟨0, h0⟩} : Finset T), (t : Q) = ∑ t ∈ (∅ : Finset T), (t : Q) := by simp
      have h2 := hT_inj h1
      exact Finset.singleton_ne_empty _ h2
    have hdisj : Disjoint A (Finset.univ.image f) := by
      rw [Finset.disjoint_left]
      intro x hxA hxf
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxf
      have : t.1 = 0 := (hf t).symm.trans (hA_ker (f t) hxA)
      exact h0_not_T (this ▸ t.2)
    have hcard : (A ∪ Finset.univ.image f).card = A.card + k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf_inj,
        Finset.card_univ, Fintype.card_coe, hTcard]
    refine ⟨(isPerfectCover_iff_inj_of_card hG_card hcard).mpr ?_, Finset.subset_union_left⟩
    intro I J hIJ
    -- Split I and J into their A-parts and T-parts.
    let eS : (A ⊕ T) ≃ (A ∪ Finset.univ.image f : Finset G) :=
      Equiv.ofBijective
        (fun s => match s with
          | Sum.inl a => ⟨a.1, Finset.mem_union_left _ a.2⟩
          | Sum.inr t => ⟨f t,
            Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ t))⟩)
        ⟨fun x y h => by
          cases x with
          | inl a =>
            cases y with
            | inl b =>
              dsimp only at h
              exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
            | inr t =>
              exfalso
              dsimp only at h
              exact Finset.disjoint_left.mp hdisj a.2
                ((Subtype.mk.inj h) ▸ Finset.mem_image_of_mem f (Finset.mem_univ t))
          | inr t =>
            cases y with
            | inl b =>
              exfalso
              dsimp only at h
              exact Finset.disjoint_left.mp hdisj b.2
                ((Subtype.mk.inj h).symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ t))
            | inr u =>
              dsimp only at h
              exact congrArg Sum.inr (hf_inj (Subtype.mk.inj h)),
         fun ⟨x, hx⟩ => by
           rcases Finset.mem_union.mp hx with hxA | hxf
           · exact ⟨Sum.inl ⟨x, hxA⟩, rfl⟩
           · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxf
             exact ⟨Sum.inr t, rfl⟩⟩
    have hsplit_sum (U : Finset (A ∪ Finset.univ.image f : Finset G)) :
        ∑ x ∈ U, (x : G) =
          (∑ a ∈ (Finset.univ.filter fun a : A => eS (Sum.inl a) ∈ U), (a : G)) +
            (∑ t ∈ (Finset.univ.filter fun t : T => eS (Sum.inr t) ∈ U), f t) := by
      have hU : U = (Finset.univ.filter fun a : A => eS (Sum.inl a) ∈ U).map
          ⟨fun a => eS (Sum.inl a), fun _ _ h => Sum.inl.inj (eS.injective h)⟩ ∪
          (Finset.univ.filter fun t : T => eS (Sum.inr t) ∈ U).map
          ⟨fun t => eS (Sum.inr t), fun _ _ h => Sum.inr.inj (eS.injective h)⟩ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          obtain ⟨s, rfl⟩ := eS.surjective x
          cases s with
          | inl a => exact Or.inl ⟨a, hx, rfl⟩
          | inr t => exact Or.inr ⟨t, hx, rfl⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩) <;> assumption
      have hd : Disjoint
          ((Finset.univ.filter fun a : A => eS (Sum.inl a) ∈ U).map
            ⟨fun a => eS (Sum.inl a), fun _ _ h => Sum.inl.inj (eS.injective h)⟩)
          ((Finset.univ.filter fun t : T => eS (Sum.inr t) ∈ U).map
            ⟨fun t => eS (Sum.inr t), fun _ _ h => Sum.inr.inj (eS.injective h)⟩) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨t, _, h2'⟩ := Finset.mem_map.mp h2
        exact Sum.inl_ne_inr (eS.injective h2'.symm)
      conv_lhs => rw [hU]
      rw [Finset.sum_union hd, Finset.sum_map, Finset.sum_map]
      rfl
    dsimp only at hIJ
    rw [hsplit_sum I, hsplit_sum J] at hIJ
    have hφIJ := congrArg φ hIJ
    simp only [map_add, map_sum, hf] at hφIJ
    have h0I : ∑ a ∈ (Finset.univ.filter fun a : A => eS (Sum.inl a) ∈ I), φ a.1 = 0 :=
      Finset.sum_eq_zero fun a _ => hA_ker a.1 a.2
    have h0J : ∑ a ∈ (Finset.univ.filter fun a : A => eS (Sum.inl a) ∈ J), φ a.1 = 0 :=
      Finset.sum_eq_zero fun a _ => hA_ker a.1 a.2
    rw [h0I, h0J, zero_add, zero_add] at hφIJ
    have hT_eq := hT_inj hφIJ
    rw [hT_eq] at hIJ
    have hA_eq := hA_inj (add_right_cancel hIJ)
    ext x
    obtain ⟨s, rfl⟩ := eS.surjective x
    cases s with
    | inl a =>
      have := Finset.ext_iff.mp hA_eq a
      simpa using this
    | inr t =>
      have := Finset.ext_iff.mp hT_eq t
      simpa using this
  -- Build the equivalence between {S // IsPerfectCover S ∧ A ⊆ S} and PType.
  let toP : {S : Finset G // IsPerfectCover S ∧ A ⊆ S} → PType := fun S =>
    let T : Finset Q := (S.1 \ A).image φ
    have hT := hfwd S
    ⟨⟨T, hT.1⟩,
     ⟨fun t => Classical.choose (Finset.mem_image.mp t.2),
      fun t => (Classical.choose_spec (Finset.mem_image.mp t.2)).2⟩⟩
  let fromP : PType → {S : Finset G // IsPerfectCover S ∧ A ⊆ S} := fun p =>
    ⟨A ∪ Finset.univ.image (fun t : p.1.1 => p.2.1 t), hbwd p⟩
  have hleft : Function.LeftInverse fromP toP := by
    rintro ⟨S, hS, hAS⟩
    apply Subtype.ext
    dsimp only [fromP, toP]
    have hinj := (hfwd ⟨S, hS, hAS⟩).2
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro (hxA | hxI)
      · exact hAS hxA
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxI
        exact (Finset.mem_sdiff.mp (Classical.choose_spec (Finset.mem_image.mp t.2)).1).1
    · intro hxS
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · right
        have hxD : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
        refine Finset.mem_image.mpr ⟨⟨φ x, Finset.mem_image_of_mem φ hxD⟩, Finset.mem_univ _, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem φ hxD))
        exact hinj hspec.1 hxD hspec.2
  have hright : Function.RightInverse fromP toP := by
    rintro ⟨⟨T, hT⟩, ⟨f, hf⟩⟩
    have h0_not_T : (0 : Q) ∉ T := by
      intro h0
      have hTc := card_of_isPerfectCover hQ hT
      have hTi := (isPerfectCover_iff_inj_of_card hQ hTc).mp hT
      exact Finset.singleton_ne_empty (⟨0, h0⟩ : T) (hTi (by simp))
    have hdisj : Disjoint A (Finset.univ.image f) := by
      rw [Finset.disjoint_left]
      intro x hxA hxf
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxf
      exact h0_not_T (((hf t).symm.trans (hA_ker (f t) hxA)) ▸ t.2)
    have hsdiff : (A ∪ Finset.univ.image f) \ A = Finset.univ.image f := by
      rw [Finset.union_sdiff_cancel_left hdisj]
    have himg : ((A ∪ Finset.univ.image f) \ A).image φ = T := by
      rw [hsdiff]
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hq⟩ => hq ▸ (hf ⟨t, ht⟩).symm ▸ ht,
        fun hq => ⟨f ⟨q, hq⟩, ⟨q, hq, rfl⟩, hf ⟨q, hq⟩⟩⟩
    have hT_sub : (toP (fromP ⟨⟨T, hT⟩, ⟨f, hf⟩⟩)).1 = ⟨T, hT⟩ := Subtype.ext himg
    apply Sigma.ext hT_sub
    have htransport :
        ∀ (T' : {T : Finset Q // IsPerfectCover T}) (hT' : T' = ⟨T, hT⟩)
          (g : {g : T'.1 → G // ∀ y : T'.1, φ (g y) = y.1}),
          (∀ t : T, g.1 ⟨t.1, (congrArg Subtype.val hT').symm ▸ t.2⟩ = f t) →
          HEq g (⟨f, hf⟩ : {g : T → G // ∀ y : T, φ (g y) = y.1}) := by
      rintro _ rfl ⟨g, hg⟩ hgf
      exact heq_of_eq (Subtype.ext (funext hgf))
    apply htransport _ hT_sub
    intro t
    dsimp only [toP, fromP]
    have hspec := Classical.choose_spec (Finset.mem_image.mp (show t.1 ∈
        ((A ∪ Finset.univ.image f) \ A).image φ from himg.symm ▸ t.2))
    have hmem : ∀ x, x ∈ (A ∪ Finset.univ.image f) \ A → x ∈ Finset.univ.image f :=
      fun x hx => hsdiff ▸ hx
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hmem _ hspec.1)
    have hvt : v = t := Subtype.ext ((hf v).symm.trans ((congrArg φ hv).trans hspec.2))
    exact hv.symm.trans (congrArg f hvt)
  rw [Nat.card_congr ⟨toP, fromP, hleft, hright⟩, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber (T : {T : Finset Q // IsPerfectCover T}) :
      Fintype.card {f : T.1 → G // ∀ t : T.1, φ (f t) = t.1} = (Fintype.card φ.ker) ^ k := by
    have hTcard : T.1.card = k := card_of_isPerfectCover hQ T.2
    let e1 : {f : T.1 → G // ∀ t : T.1, φ (f t) = t.1} ≃ ∀ t : T.1, {g : G // φ g = t.1} :=
      Equiv.subtypePiEquivPi (p := fun (t : T.1) (g : G) => φ g = t.1)
    rw [Fintype.card_congr e1, Fintype.card_pi]
    have hcoset (t : T.1) : Fintype.card {g : G // φ g = t.1} = Fintype.card φ.ker := by
      obtain ⟨g₀, hg₀⟩ := hφ t.1
      refine Fintype.card_congr
        ⟨fun x => ⟨x.1 - g₀, by change φ (x.1 - g₀) = 0; rw [map_sub, x.2, hg₀, sub_self]⟩,
         fun h => ⟨h.1 + g₀, by rw [map_add, show φ h.1 = 0 from h.2, zero_add, hg₀]⟩,
         fun x => Subtype.ext (sub_add_cancel x.1 g₀),
         fun h => Subtype.ext (add_sub_cancel_right h.1 g₀)⟩
    simp [hcoset, hTcard]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [count, Nat.card_eq_fintype_card]

/-! ### Part 2: Proof of `count_zmod_two_pow_prod_recurrence` (Theorem 3) -/

private def halfElem (k : ℕ) : ZMod (2 ^ k) := (2 ^ (k - 1) : ℕ)

private theorem two_mul_halfElem (k : ℕ) : (2 : ℕ) • halfElem k = 0 := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    have h : ((2 * 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).2
      rw [pow_succ']
    simpa only [halfElem, Nat.succ_sub_one, two_mul, Nat.cast_add, two_nsmul] using h

private theorem halfElem_ne_zero {k : ℕ} (hk : 1 ≤ k) : halfElem k ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro h
  have h' : ((2 ^ j : ℕ) : ZMod (2 ^ (j + 1))) = 0 := by simpa [halfElem] using h
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h'
  have hp : 0 < 2 ^ j := pow_pos (by decide) _
  exact Nat.not_dvd_of_pos_of_lt hp (by rw [pow_succ']; omega) hd

private theorem eq_zero_or_halfElem_of_two_nsmul {k : ℕ} {x : ZMod (2 ^ k)}
    (hx : (2 : ℕ) • x = 0) : x = 0 ∨ x = halfElem k := by
  let _ : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hval := x.val_lt
  cases k with
  | zero =>
    have hv : x.val = 0 := by simpa using hval
    exact Or.inl (by rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero])
  | succ k =>
    have h : ((2 * x.val : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      simpa only [two_mul, Nat.cast_add, ZMod.natCast_zmod_val, two_nsmul] using hx
    have hd : 2 * 2 ^ k ∣ 2 * x.val := by
      simpa only [pow_succ'] using (ZMod.natCast_eq_zero_iff _ _).1 h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    rw [hq, pow_succ'] at hval
    have hq2 : q < 2 := by
      by_contra hnot
      have hle : 2 ^ k * 2 ≤ 2 ^ k * q := Nat.mul_le_mul_left _ (by omega)
      exact (not_lt_of_ge hle) (by simpa only [Nat.mul_comm 2 (2 ^ k)] using hval)
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, hq, mul_zero, Nat.cast_zero])
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hq, mul_one]; simp [halfElem])

private theorem zmod_castHom_ker_eq_pair {k : ℕ} (hk : 1 ≤ k) :
    let h := ZMod.castHom (pow_dvd_pow 2 (by omega : k - 1 ≤ k)) (ZMod (2 ^ (k - 1)))
    (∀ x : ZMod (2 ^ k), h x = 0 ↔ x = 0 ∨ x = halfElem k) := by
  intro h x
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hcast : h x = (x.val : ZMod (2 ^ j)) := by
    simp only [h, Nat.succ_sub_one, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hv := x.val_lt
    rw [hq, pow_succ] at hv
    have hq2 : q < 2 := by
      by_contra hge
      have : 2 ^ j * 2 ≤ 2 ^ j * q := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; rw [← ZMod.natCast_zmod_val x, hq, mul_zero, Nat.cast_zero]
    · right; rw [← ZMod.natCast_zmod_val x, hq, mul_one]; simp [halfElem]
  · rintro (rfl | rfl)
    · simp
    · simp only [halfElem, Nat.succ_sub_one]
      have hlt : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)
      rw [ZMod.val_natCast_of_lt hlt]

private theorem count_zmod_two_pow_prod_recurrence_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℤ) =
      2 ^ (m + n - 1) * (count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ n)) +
        2 * count (ZMod (2 ^ m) × ZMod (2 ^ (n - 1)))) -
      3 * 2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1))) := by
  classical
  let G := ZMod (2 ^ m) × ZMod (2 ^ n)
  let e1 : G := (halfElem m, 0)
  let e2 : G := (0, halfElem n)
  let e3 : G := (halfElem m, halfElem n)
  have he1_ne : e1 ≠ 0 := fun h => halfElem_ne_zero (by omega) (congrArg Prod.fst h)
  have he2_ne : e2 ≠ 0 := fun h => halfElem_ne_zero hn (congrArg Prod.snd h)
  have he3_ne : e3 ≠ 0 := fun h => halfElem_ne_zero hn (congrArg Prod.snd h)
  have he12 : e1 ≠ e2 := fun h => halfElem_ne_zero (by omega) (congrArg Prod.fst h)
  have he13 : e1 ≠ e3 := fun h => halfElem_ne_zero hn (congrArg Prod.snd h).symm
  have he23 : e2 ≠ e3 := fun h => halfElem_ne_zero (by omega) (congrArg Prod.fst h).symm
  have he1_add_e2 : e1 + e2 = e3 := Prod.ext (add_zero _) (zero_add _)
  have he1_add_e3 : e1 + e3 = e2 :=
    Prod.ext (by change halfElem m + halfElem m = 0; rw [← two_nsmul, two_mul_halfElem])
      (zero_add _)
  have he2_add_e3 : e2 + e3 = e1 :=
    Prod.ext (zero_add _)
      (by change halfElem n + halfElem n = 0; rw [← two_nsmul, two_mul_halfElem])
  -- Define the three sets of perfect covers containing e1, e2, e3.
  let U : Finset (Finset G) := Finset.univ.filter IsPerfectCover
  let E1 : Finset (Finset G) := U.filter (e1 ∈ ·)
  let E2 : Finset (Finset G) := U.filter (e2 ∈ ·)
  let E3 : Finset (Finset G) := U.filter (e3 ∈ ·)
  have hU_card : U.card = count G := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcover_union : U = E1 ∪ E2 ∪ E3 := by
    ext S
    simp only [U, E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hS
      obtain ⟨x, hxS, hx2⟩ := exists_addOrderOf_eq_two_of_isPerfectCover (m := m) (n := n)
        (by omega) hS
      have hne0 : x ≠ 0 := fun h => by simp [h] at hx2
      have h2x : (2 : ℕ) • x = 0 := by simpa [hx2] using addOrderOf_nsmul_eq_zero x
      rcases eq_zero_or_halfElem_of_two_nsmul (congrArg Prod.fst h2x) with hx1 | hx1 <;>
        rcases eq_zero_or_halfElem_of_two_nsmul (congrArg Prod.snd h2x) with hx2' | hx2'
      · exact (hne0 (Prod.ext hx1 hx2')).elim
      · have hxe : x = e2 := Prod.ext hx1 hx2'; exact Or.inl (Or.inr ⟨hS, hxe ▸ hxS⟩)
      · have hxe : x = e1 := Prod.ext hx1 hx2'; exact Or.inl (Or.inl ⟨hS, hxe ▸ hxS⟩)
      · have hxe : x = e3 := Prod.ext hx1 hx2'; exact Or.inr ⟨hS, hxe ▸ hxS⟩
    · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
  have htriple_empty : E1 ∩ E2 ∩ E3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [E1, E2, E3, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨⟨⟨hScov, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩
    have hG_card : Fintype.card G = 2 ^ (m + n) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, pow_add]
    have hinj := (isPerfectCover_iff_card_and_inj hG_card).mp hScov |>.2
    let I12 : Finset S := {⟨e1, h1⟩, ⟨e2, h2⟩}
    let I3 : Finset S := {⟨e3, h3⟩}
    have hsum : ∑ x ∈ I12, (x : G) = ∑ x ∈ I3, (x : G) := by
      simp only [I12, I3, Finset.sum_pair (show (⟨e1, h1⟩ : S) ≠ ⟨e2, h2⟩ from
        fun h => he12 (congrArg Subtype.val h)), Finset.sum_singleton, he1_add_e2]
    have heq := hinj hsum
    have hmem : (⟨e1, h1⟩ : S) ∈ I3 := heq ▸ Finset.mem_insert_self _ _
    exact he13 (congrArg Subtype.val (Finset.mem_singleton.mp hmem))
  -- Inclusion-exclusion for 3 sets with empty triple intersection.
  have hie : (U.card : ℤ) = (E1.card : ℤ) + (E2.card : ℤ) + (E3.card : ℤ) -
      ((E1 ∩ E2).card : ℤ) - ((E1 ∩ E3).card : ℤ) - ((E2 ∩ E3).card : ℤ) := by
    have h1 := Finset.card_union_add_card_inter (E1 ∪ E2) E3
    have h2 := Finset.card_union_add_card_inter E1 E2
    have h3 : (E1 ∪ E2) ∩ E3 = (E1 ∩ E3) ∪ (E2 ∩ E3) := Finset.union_inter_distrib_right E1 E2 E3
    have h4 := Finset.card_union_add_card_inter (E1 ∩ E3) (E2 ∩ E3)
    have h5 : (E1 ∩ E3) ∩ (E2 ∩ E3) = E1 ∩ E2 ∩ E3 := by ext x; simp
    rw [h5, htriple_empty, Finset.card_empty, add_zero] at h4
    rw [h3] at h1
    rw [hcover_union]
    omega
  -- Helper to convert Finset filter card to Nat.card {S // IsPerfectCover S ∧ A ⊆ S}.
  have hcard_pair (A : Finset G) :
      (U.filter (A ⊆ ·)).card = Nat.card {S : Finset G // IsPerfectCover S ∧ A ⊆ S} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext S; simp [U]
  -- Helper: singleton {e} is a perfect cover of a 2-element kernel {0, e}.
  have hcov_single {Q : Type} [AddCommGroup Q] [DecidableEq Q] (φ : G →+ Q)
      (e : G) (hne : e ≠ 0) (hker : ∀ x : G, φ x = 0 ↔ x = 0 ∨ x = e) :
      ∀ h ∈ φ.ker, (Finset.univ.filter fun I : Finset ({e} : Finset G) =>
        ∑ a ∈ I, (a : G) = h).card = 1 := by
    intro h hh
    rcases (hker h).mp hh with hh_eq | hh_eq
    · rw [hh_eq]
      have hfilt : (Finset.univ.filter fun I : Finset ({e} : Finset G) =>
          ∑ a ∈ I, (a : G) = 0) = {∅} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hI
          by_contra hneI
          have hIeq : I = {⟨e, Finset.mem_singleton_self e⟩} := by
            ext ⟨x, hx⟩
            have hx' := Finset.mem_singleton.mp hx; subst hx'
            simp only [Finset.mem_singleton, iff_true]
            by_contra hnot
            exact hneI (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨y, hy⟩ hyI => by
              have := Finset.mem_singleton.mp hy; subst this; exact hnot hyI)
          rw [hIeq, Finset.sum_singleton] at hI
          exact hne hI
        · rintro rfl; simp
      rw [hfilt, Finset.card_singleton]
    · rw [hh_eq]
      have hfilt : (Finset.univ.filter fun I : Finset ({e} : Finset G) =>
          ∑ a ∈ I, (a : G) = e) = {{⟨e, Finset.mem_singleton_self e⟩}} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hI
          by_cases hempty : I = ∅
          · rw [hempty, Finset.sum_empty] at hI; exact (hne hI.symm).elim
          · ext ⟨x, hx⟩
            have hx' := Finset.mem_singleton.mp hx; subst hx'
            simp only [Finset.mem_singleton, iff_true]
            by_contra hnot
            exact hempty (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨y, hy⟩ hyI => by
              have := Finset.mem_singleton.mp hy; subst this; exact hnot hyI)
        · rintro rfl; simp
      rw [hfilt, Finset.card_singleton]
  -- Helper: pair {a, b} of distinct order-2 elements covers {0, a, b, a+b}.
  have hcov_pair {Q : Type} [AddCommGroup Q] [DecidableEq Q] (φ : G →+ Q)
      (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
      (h2a : (2 : ℕ) • a = 0) (h2b : (2 : ℕ) • b = 0)
      (hker : ∀ x : G, φ x = 0 ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a + b) :
      ∀ h ∈ φ.ker, (Finset.univ.filter fun I : Finset ({a, b} : Finset G) =>
        ∑ x ∈ I, (x : G) = h).card = 1 := by
    have hab_ne0 : a + b ≠ 0 := by
      intro h0
      have h1 : a = -b := eq_neg_of_add_eq_zero_left h0
      have h2 : -b = b := by
        have := h2b; rw [two_nsmul] at this; exact (eq_neg_of_add_eq_zero_left this).symm
      exact hab (h1.trans h2)
    have hcard_ab : ({a, b} : Finset G).card = 2 := Finset.card_pair hab
    have hker_card4 : Fintype.card φ.ker = 4 := by
      have hne_ab_a : a + b ≠ a := fun h => hb (add_left_cancel (h.trans (add_zero a).symm))
      have hne_ab_b : a + b ≠ b := fun h => ha (add_right_cancel (h.trans (zero_add b).symm))
      rw [Fintype.card_of_subtype ({0, a, b, a + b} : Finset G) (fun x => by
        change x ∈ ({0, a, b, a + b} : Finset G) ↔ φ x = 0; simp [hker]),
        Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm, hab_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hne_ab_a.symm]),
        Finset.card_insert_of_notMem (by simp [hne_ab_b.symm]), Finset.card_singleton]
    have hsum_mem (I : Finset ({a, b} : Finset G)) : ∑ x ∈ I, (x : G) ∈ φ.ker :=
      φ.ker.sum_mem fun x _ => (hker x.1).mpr (by
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hx))))
    have hsurj : Function.Surjective (fun I : Finset ({a, b} : Finset G) =>
        (⟨∑ x ∈ I, (x : G), hsum_mem I⟩ : φ.ker)) := by
      rintro ⟨h, hh⟩
      rcases (hker h).mp hh with hh_eq | hh_eq | hh_eq | hh_eq
      · exact ⟨∅, Subtype.ext (by simp [hh_eq])⟩
      · exact ⟨{⟨a, Finset.mem_insert_self a {b}⟩}, Subtype.ext (by simp [hh_eq])⟩
      · exact ⟨{⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩},
          Subtype.ext (by simp [hh_eq])⟩
      · refine ⟨{⟨a, Finset.mem_insert_self a {b}⟩,
            ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩}, Subtype.ext ?_⟩
        change ∑ x ∈ ({⟨a, Finset.mem_insert_self a {b}⟩,
            ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} :
            Finset ({a, b} : Finset G)), (x : G) = h
        rw [hh_eq, Finset.sum_pair (fun h => hab (Subtype.mk.inj h))]
    have hbij : Function.Bijective (fun I : Finset ({a, b} : Finset G) =>
        (⟨∑ x ∈ I, (x : G), hsum_mem I⟩ : φ.ker)) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by
        rw [Fintype.card_finset, Fintype.card_coe, hcard_ab, hker_card4]; decide⟩
    intro h hh
    obtain ⟨I, hI⟩ := hbij.2 ⟨h, hh⟩
    have hfilt : (Finset.univ.filter fun U : Finset ({a, b} : Finset G) =>
        ∑ x ∈ U, (x : G) = h) = {I} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hU => hbij.1 ((Subtype.ext hU).trans hI.symm),
        fun hU => hU ▸ congrArg Subtype.val hI⟩
    rw [hfilt, Finset.card_singleton]
  -- Compute |E1| via φ1 : G →+ ZMod (2^(m-1)) × ZMod (2^n).
  have hE1 : E1.card = 2 ^ (m + n - 1) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ n)) := by
    let hm_cast := ZMod.castHom (pow_dvd_pow 2 (by omega : m - 1 ≤ m)) (ZMod (2 ^ (m - 1)))
    let φ1 : G →+ ZMod (2 ^ (m - 1)) × ZMod (2 ^ n) :=
      AddMonoidHom.prodMap hm_cast.toAddMonoidHom (AddMonoidHom.id _)
    have hφ1_surj : Function.Surjective φ1 := by
      rintro ⟨x, y⟩
      obtain ⟨x', hx'⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (by omega : m - 1 ≤ m)) x
      exact ⟨(x', y), Prod.ext hx' rfl⟩
    have hker1 : ∀ x : G, φ1 x = 0 ↔ x = 0 ∨ x = e1 := by
      rintro ⟨x, y⟩
      change (hm_cast x, y) = (0, 0) ↔ (x, y) = (0, 0) ∨ (x, y) = (halfElem m, 0)
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
        zmod_castHom_ker_eq_pair (by omega : 1 ≤ m)]
      tauto
    have hE1_eq : E1 = U.filter ({e1} ⊆ ·) := by ext S; simp [E1]
    rw [hE1_eq, hcard_pair]
    have hQ : Fintype.card (ZMod (2 ^ (m - 1)) × ZMod (2 ^ n)) = 2 ^ (m + n - 1) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]; congr 1; omega
    have hres := card_perfectCover_superset_of_surjective φ1 hφ1_surj hQ {e1}
      (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact (hker1 e1).mpr (Or.inr rfl))
      (hcov_single φ1 e1 he1_ne hker1)
    have hker_card : Fintype.card φ1.ker = 2 := by
      rw [Fintype.card_of_subtype ({0, e1} : Finset G) (fun x => by
        change x ∈ ({0, e1} : Finset G) ↔ φ1 x = 0; simp [hker1]), Finset.card_pair he1_ne.symm]
    rw [hres, hker_card]
  -- Compute |E2| via φ2 : G →+ ZMod (2^m) × ZMod (2^(n-1)).
  have hE2 : E2.card = 2 ^ (m + n - 1) * count (ZMod (2 ^ m) × ZMod (2 ^ (n - 1))) := by
    let hn_cast := ZMod.castHom (pow_dvd_pow 2 (by omega : n - 1 ≤ n)) (ZMod (2 ^ (n - 1)))
    let φ2 : G →+ ZMod (2 ^ m) × ZMod (2 ^ (n - 1)) :=
      AddMonoidHom.prodMap (AddMonoidHom.id _) hn_cast.toAddMonoidHom
    have hφ2_surj : Function.Surjective φ2 := by
      rintro ⟨x, y⟩
      obtain ⟨y', hy'⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (by omega : n - 1 ≤ n)) y
      exact ⟨(x, y'), Prod.ext rfl hy'⟩
    have hker2 : ∀ x : G, φ2 x = 0 ↔ x = 0 ∨ x = e2 := by
      rintro ⟨x, y⟩
      change (x, hn_cast y) = (0, 0) ↔ (x, y) = (0, 0) ∨ (x, y) = (0, halfElem n)
      rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, zmod_castHom_ker_eq_pair hn]
      tauto
    have hE2_eq : E2 = U.filter ({e2} ⊆ ·) := by ext S; simp [E2]
    rw [hE2_eq, hcard_pair]
    have hQ : Fintype.card (ZMod (2 ^ m) × ZMod (2 ^ (n - 1))) = 2 ^ (m + n - 1) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]; congr 1; omega
    have hres := card_perfectCover_superset_of_surjective φ2 hφ2_surj hQ {e2}
      (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact (hker2 e2).mpr (Or.inr rfl))
      (hcov_single φ2 e2 he2_ne hker2)
    have hker_card : Fintype.card φ2.ker = 2 := by
      rw [Fintype.card_of_subtype ({0, e2} : Finset G) (fun x => by
        change x ∈ ({0, e2} : Finset G) ↔ φ2 x = 0; simp [hker2]), Finset.card_pair he2_ne.symm]
    rw [hres, hker_card]
  -- Compute |E3| = |E2| via shear automorphism (x, y) ↦ (x + 2^(m-n) * y.val, y) taking e2 ↦ e3.
  have hE3 : E3.card = E2.card := by
    let ψ : ZMod (2 ^ n) →+ ZMod (2 ^ m) :=
      { toFun := fun y => ((2 ^ (m - n) * y.val : ℕ) : ZMod (2 ^ m))
        map_zero' := by simp
        map_add' := fun y₁ y₂ => by
          rw [ZMod.val_add]
          have hdvd : (2 ^ m : ℕ) ∣ 2 ^ (m - n) * (2 ^ n * ((y₁.val + y₂.val) / 2 ^ n)) := by
            rw [← mul_assoc, ← pow_add, show m - n + n = m by omega]
            exact dvd_mul_right _ _
          have hmod : 2 ^ (m - n) * ((y₁.val + y₂.val) % 2 ^ n) +
              2 ^ (m - n) * (2 ^ n * ((y₁.val + y₂.val) / 2 ^ n)) =
              2 ^ (m - n) * y₁.val + 2 ^ (m - n) * y₂.val := by
            rw [← mul_add, Nat.mod_add_div, mul_add]
          have hcast := congrArg (Nat.cast (R := ZMod (2 ^ m))) hmod
          simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero] at hcast
          exact hcast }
    let α : G ≃+ G :=
      { toFun := fun p => (p.1 + ψ p.2, p.2)
        invFun := fun p => (p.1 - ψ p.2, p.2)
        left_inv := fun p => Prod.ext (add_sub_cancel_right _ _) rfl
        right_inv := fun p => Prod.ext (sub_add_cancel _ _) rfl
        map_add' := fun p q =>
          Prod.ext (by change p.1 + q.1 + ψ (p.2 + q.2) = (p.1 + ψ p.2) + (q.1 + ψ q.2)
                       rw [map_add]; abel) rfl }
    have hα_e2 : α e2 = e3 := by
      refine Prod.ext ?_ rfl
      change 0 + ψ (halfElem n) = halfElem m
      simp only [zero_add, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, halfElem]
      have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [ZMod.val_natCast_of_lt hlt, ← pow_add, show m - n + (n - 1) = m - 1 by omega]
    have hcov_α (S : Finset G) : IsPerfectCover (S.map α.toEquiv.toEmbedding) ↔
      IsPerfectCover S := by
      have h (x : G) :
          coverCount (fun y : S.map α.toEquiv.toEmbedding => (y : G)) (α x) =
            coverCount (fun y : S => (y : G)) x := by
        rw [← coverCount_reindex (S.equivMap α.toEquiv.toEmbedding)]
        unfold coverCount
        congr 1; apply Finset.filter_congr; intro I _
        change (∑ i ∈ I, α (i : G)) = α x ↔ (∑ i ∈ I, (i : G)) = x
        rw [← map_sum, α.injective.eq_iff]
      constructor
      · intro hS x; exact (h x).symm.trans (hS (α x))
      · intro hS x; obtain ⟨y, rfl⟩ := α.surjective x; exact (h y).trans (hS y)
    symm
    refine Finset.card_bij (fun S _ => S.map α.toEquiv.toEmbedding) ?_ ?_ ?_
    · intro S hS
      simp only [E3, E2, U, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨(hcov_α S).mpr hS.1, Finset.mem_map.mpr ⟨e2, hS.2, hα_e2⟩⟩
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective α.toEquiv.toEmbedding h
    · intro S hS
      simp only [E3, E2, U, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨S.map α.symm.toEquiv.toEmbedding, ⟨?_, ?_⟩, ?_⟩
      · have hback : (S.map α.symm.toEquiv.toEmbedding).map α.toEquiv.toEmbedding = S := by
          ext x; simp
        exact (hcov_α _).mp (hback.symm ▸ hS.1)
      · exact Finset.mem_map.mpr ⟨e3, hS.2, by rw [← hα_e2]; exact α.symm_apply_apply e2⟩
      · ext x; simp
  -- Compute |E1 ∩ E2|, |E1 ∩ E3|, |E2 ∩ E3| via φ12 : G →+ ZMod (2^(m-1)) × ZMod (2^(n-1)).
  let hm_cast := ZMod.castHom (pow_dvd_pow 2 (by omega : m - 1 ≤ m)) (ZMod (2 ^ (m - 1)))
  let hn_cast := ZMod.castHom (pow_dvd_pow 2 (by omega : n - 1 ≤ n)) (ZMod (2 ^ (n - 1)))
  let φ12 : G →+ ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1)) :=
    AddMonoidHom.prodMap hm_cast.toAddMonoidHom hn_cast.toAddMonoidHom
  have hφ12_surj : Function.Surjective φ12 := by
    rintro ⟨x, y⟩
    obtain ⟨x', hx'⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (by omega : m - 1 ≤ m)) x
    obtain ⟨y', hy'⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (by omega : n - 1 ≤ n)) y
    exact ⟨(x', y'), Prod.ext hx' hy'⟩
  have hker12 : ∀ x : G, φ12 x = 0 ↔ x = 0 ∨ x = e1 ∨ x = e2 ∨ x = e3 := by
    rintro ⟨x, y⟩
    change (hm_cast x, hn_cast y) = (0, 0) ↔
      (x, y) = (0, 0) ∨ (x, y) = (halfElem m, 0) ∨
        (x, y) = (0, halfElem n) ∨ (x, y) = (halfElem m, halfElem n)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
      zmod_castHom_ker_eq_pair (by omega : 1 ≤ m), zmod_castHom_ker_eq_pair hn]
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inr hx, Or.inl hy⟩
      · exact ⟨Or.inl hx, Or.inr hy⟩
      · exact ⟨Or.inr hx, Or.inr hy⟩
  have hker12_card : Fintype.card φ12.ker = 4 := by
    rw [Fintype.card_of_subtype ({0, e1, e2, e3} : Finset G) (fun x => by
        change x ∈ ({0, e1, e2, e3} : Finset G) ↔ φ12 x = 0; simp [hker12]),
      Finset.card_insert_of_notMem (by simp [he1_ne.symm, he2_ne.symm, he3_ne.symm]),
      Finset.card_insert_of_notMem (by simp [he12, he13]),
      Finset.card_insert_of_notMem (by simp [he23]), Finset.card_singleton]
  have hQ12 : Fintype.card (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1))) = 2 ^ (m + n - 2) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]; congr 1; omega
  have hpow4 : (4 : ℕ) ^ (m + n - 2) = 2 ^ (2 * m + 2 * n - 4) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; omega
  have h2e1 : (2 : ℕ) • e1 = 0 := Prod.ext (two_mul_halfElem m) (nsmul_zero 2)
  have h2e2 : (2 : ℕ) • e2 = 0 := Prod.ext (nsmul_zero 2) (two_mul_halfElem n)
  have h2e3 : (2 : ℕ) • e3 = 0 := Prod.ext (two_mul_halfElem m) (two_mul_halfElem n)
  have hE12 : (E1 ∩ E2).card =
      2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1))) := by
    have heq : E1 ∩ E2 = U.filter ({e1, e2} ⊆ ·) := by
      ext S
      simp only [E1, E2, Finset.mem_inter, Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hU, h1⟩, _, h2⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
    rw [heq, hcard_pair]
    have hres := card_perfectCover_superset_of_surjective φ12 hφ12_surj hQ12 {e1, e2}
      (fun a ha => (hker12 a).mpr (by
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h)))))
      (hcov_pair φ12 e1 e2 he1_ne he2_ne he12 h2e1 h2e2 (by
        intro x; rw [he1_add_e2]; exact hker12 x))
    rw [hres, hker12_card, hpow4]
  have hE13 : (E1 ∩ E3).card =
      2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1))) := by
    have heq : E1 ∩ E3 = U.filter ({e1, e3} ⊆ ·) := by
      ext S
      simp only [E1, E3, Finset.mem_inter, Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hU, h1⟩, _, h2⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
    rw [heq, hcard_pair]
    have hker13 : ∀ x : G, φ12 x = 0 ↔ x = 0 ∨ x = e1 ∨ x = e3 ∨ x = e1 + e3 := by
      intro x; rw [hker12, he1_add_e3]
      exact ⟨fun h => by rcases h with h | h | h | h
                         · exact Or.inl h
                         · exact Or.inr (Or.inl h)
                         · exact Or.inr (Or.inr (Or.inr h))
                         · exact Or.inr (Or.inr (Or.inl h)),
             fun h => by rcases h with h | h | h | h
                         · exact Or.inl h
                         · exact Or.inr (Or.inl h)
                         · exact Or.inr (Or.inr (Or.inr h))
                         · exact Or.inr (Or.inr (Or.inl h))⟩
    have hres := card_perfectCover_superset_of_surjective φ12 hφ12_surj hQ12 {e1, e3}
      (fun a ha => (hker12 a).mpr (by
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))))
      (hcov_pair φ12 e1 e3 he1_ne he3_ne he13 h2e1 h2e3 hker13)
    rw [hres, hker12_card, hpow4]
  have hE23 : (E2 ∩ E3).card =
      2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1))) := by
    have heq : E2 ∩ E3 = U.filter ({e2, e3} ⊆ ·) := by
      ext S
      simp only [E2, E3, Finset.mem_inter, Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hU, h1⟩, _, h2⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
    rw [heq, hcard_pair]
    have hker23 : ∀ x : G, φ12 x = 0 ↔ x = 0 ∨ x = e2 ∨ x = e3 ∨ x = e2 + e3 := by
      intro x; rw [hker12, he2_add_e3]
      exact ⟨fun h => by rcases h with h | h | h | h
                         · exact Or.inl h
                         · exact Or.inr (Or.inr (Or.inr h))
                         · exact Or.inr (Or.inl h)
                         · exact Or.inr (Or.inr (Or.inl h)),
             fun h => by rcases h with h | h | h | h
                         · exact Or.inl h
                         · exact Or.inr (Or.inr (Or.inl h))
                         · exact Or.inr (Or.inr (Or.inr h))
                         · exact Or.inr (Or.inl h)⟩
    have hres := card_perfectCover_superset_of_surjective φ12 hφ12_surj hQ12 {e2, e3}
      (fun a ha => (hker12 a).mpr (by
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))))
      (hcov_pair φ12 e2 e3 he2_ne he3_ne he23 h2e2 h2e3 hker23)
    rw [hres, hker12_card, hpow4]
  rw [← hU_card, hie, hE3, hE1, hE2, hE12, hE13, hE23]
  push_cast
  ring

private theorem count_zmod_two_pow_prod_zero (m : ℕ) :
    count (ZMod (2 ^ m) × ZMod (2 ^ 0)) = 2 ^ (m * (m - 1) / 2) := by
  have e : ZMod (2 ^ m) × ZMod (2 ^ 0) ≃+ ZMod (2 ^ m) :=
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by
        have hy : y.val < 1 := by simpa using y.val_lt
        have hy0 : y.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero])
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  rw [count_addEquiv e, count_zmod_two_pow]

/-- **Perfect covers of a product of two cyclic 2-groups.** Write $C(K)$ for the number of
perfect covers of a group $K$, and $a_{m,n} = C(\mathbb{Z}_{2^m} \oplus \mathbb{Z}_{2^n})$.
For all $m \ge n \ge 1$,
$a_{m,n} = 2^{m+n-1} (a_{m-1,n} + 2 a_{m,n-1}) -
3 \cdot 2^{2m+2n-4} \, a_{m-1,n-1}$.
Moreover, for every $n \ge 0$ there is a polynomial $p$ of degree $n$ with rational coefficients
such that $a_{m,n} = 2^{(m-1)n} \, 2^{m(m-1)/2} \, p(m)$ for all $m \ge n$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 3
(`jis-2025-25.7.8-thm-3`). -/
public theorem count_zmod_two_pow_prod_recurrence :
    (∀ m n : ℕ, 1 ≤ n → n ≤ m →
      (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℤ) =
        2 ^ (m + n - 1) * (count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ n)) +
          2 * count (ZMod (2 ^ m) × ZMod (2 ^ (n - 1)))) -
        3 * 2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1)))) ∧
    ∀ n : ℕ, ∃ p : Polynomial ℚ, p.natDegree = n ∧ ∀ m : ℕ, n ≤ m →
      (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℚ) =
        2 ^ ((m - 1) * n) * 2 ^ (m * (m - 1) / 2) * p.eval (m : ℚ) := by
  refine ⟨fun m n hn hnm => count_zmod_two_pow_prod_recurrence_eq hn hnm, ?_⟩
  -- Prove a stronger induction statement keeping track of positive leading coefficient.
  suffices h : ∀ n : ℕ, ∃ p : Polynomial ℚ, p.natDegree = n ∧ 0 < p.leadingCoeff ∧
      ∀ m : ℕ, n ≤ m →
        (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℚ) =
          2 ^ ((m - 1) * n) * 2 ^ (m * (m - 1) / 2) * p.eval (m : ℚ) by
    intro n; obtain ⟨p, hp, _, hev⟩ := h n; exact ⟨p, hp, hev⟩
  intro n
  induction n with
  | zero =>
    refine ⟨1, Polynomial.natDegree_one, by simp, fun m _ => ?_⟩
    rw [count_zmod_two_pow_prod_zero]
    simp
  | succ n ih =>
    obtain ⟨p, hp_deg, hp_lc, hp_ev⟩ := ih
    let R : Polynomial ℚ :=
      Polynomial.C ((2 : ℚ) ^ (n + 2)) * p -
        Polynomial.C (3 * (2 : ℚ) ^ n) * p.comp (Polynomial.X - 1)
    have hR_deg : R.natDegree = n ∧ R.leadingCoeff = (2 : ℚ) ^ n * p.leadingCoeff := by
      have hp_ne : p ≠ 0 := fun h0 => by simp [h0] at hp_lc
      have hcomp_deg : (p.comp (Polynomial.X - 1)).natDegree = n := by
        rw [Polynomial.natDegree_comp, hp_deg, show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
          Polynomial.natDegree_X_sub_C, mul_one]
      have hcomp_lc : (p.comp (Polynomial.X - 1)).leadingCoeff = p.leadingCoeff := by
        rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
          Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
          Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
      have hcoeff_n : R.coeff n = (2 : ℚ) ^ n * p.leadingCoeff := by
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [← hp_deg, ← Polynomial.leadingCoeff, hp_deg, ← hcomp_deg, ← Polynomial.leadingCoeff,
          hcomp_lc]
        ring
      have hcoeff_ne : R.coeff n ≠ 0 := by
        rw [hcoeff_n]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hp_lc.ne'
      have hle : R.natDegree ≤ n := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans hp_deg.le
        · exact (Polynomial.natDegree_C_mul_le _ _).trans hcomp_deg.le
      have hge : n ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
      have hdeg : R.natDegree = n := le_antisymm hle hge
      exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff_n]⟩
    have hR_ne : R ≠ 0 := by
      intro h0
      have h1 := hR_deg.2
      rw [h0, Polynomial.leadingCoeff_zero] at h1
      have : (0 : ℚ) < (2 : ℚ) ^ n * p.leadingCoeff := mul_pos (by positivity) hp_lc
      linarith
    obtain ⟨Q₀, hQ₀_diff, hQ₀_deg, _⟩ := exists_poly_backward_diff R
    have hQ₀_deg' : Q₀.natDegree = n + 1 := by rw [hQ₀_deg hR_ne, hR_deg.1]
    -- Adjust constant term so Q(n + 1) matches the base case m = n + 1.
    let val0 : ℚ := (count (ZMod (2 ^ (n + 1)) × ZMod (2 ^ (n + 1))) : ℚ) /
      ((2 : ℚ) ^ (n * (n + 1)) * 2 ^ ((n + 1) * n / 2))
    let Q : Polynomial ℚ := Q₀ + Polynomial.C (val0 - Q₀.eval ((n + 1 : ℕ) : ℚ))
    have hQ_deg : Q.natDegree = n + 1 := by
      have hlt : (Polynomial.C (val0 - Q₀.eval ((n + 1 : ℕ) : ℚ))).natDegree < Q₀.natDegree := by
        rw [Polynomial.natDegree_C, hQ₀_deg']; exact Nat.succ_pos n
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hQ₀_deg']
    have hQ_diff : Q - Q.comp (Polynomial.X - 1) = R := by
      simp only [Q, Polynomial.add_comp, Polynomial.C_comp]
      rw [show Q₀ + Polynomial.C (val0 - Q₀.eval ((n + 1 : ℕ) : ℚ)) -
          (Q₀.comp (Polynomial.X - 1) + Polynomial.C (val0 - Q₀.eval ((n + 1 : ℕ) : ℚ))) =
          Q₀ - Q₀.comp (Polynomial.X - 1) by ring]
      exact hQ₀_diff
    have hQ_ev : ∀ m : ℕ, n + 1 ≤ m →
        (count (ZMod (2 ^ m) × ZMod (2 ^ (n + 1))) : ℚ) =
          2 ^ ((m - 1) * (n + 1)) * 2 ^ (m * (m - 1) / 2) * Q.eval (m : ℚ) := by
      intro m hm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction t with
      | zero =>
        simp only [add_zero, Nat.add_sub_cancel, Q, Polynomial.eval_add, Polynomial.eval_C,
          add_sub_cancel]
        have hpos : (2 : ℚ) ^ (n * (n + 1)) * 2 ^ ((n + 1) * n / 2) ≠ 0 := by positivity
        dsimp only [val0]
        field_simp [hpos]
      | succ t iht =>
        let m' := n + 1 + t
        have hrec := count_zmod_two_pow_prod_recurrence_eq (m := m' + 1) (n := n + 1)
          (by omega) (by omega)
        have hrecQ : (count (ZMod (2 ^ (m' + 1)) × ZMod (2 ^ (n + 1))) : ℚ) =
            (2 : ℚ) ^ (m' + 1 + (n + 1) - 1) *
              ((count (ZMod (2 ^ m') × ZMod (2 ^ (n + 1))) : ℚ) +
                2 * (count (ZMod (2 ^ (m' + 1)) × ZMod (2 ^ n)) : ℚ)) -
            3 * (2 : ℚ) ^ (2 * (m' + 1) + 2 * (n + 1) - 4) *
              (count (ZMod (2 ^ m') × ZMod (2 ^ n)) : ℚ) := by
          have hsub1 : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
          have hsub2 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [hsub1, hsub2] at hrec
          have := congrArg (Int.cast (R := ℚ)) hrec
          simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul,
            Int.cast_add, Int.cast_pow, Int.cast_ofNat] using this
        have hQstep : Q.eval ((m' + 1 : ℕ) : ℚ) - Q.eval (m' : ℚ) =
            (2 : ℚ) ^ (n + 2) * p.eval ((m' + 1 : ℕ) : ℚ) -
              3 * (2 : ℚ) ^ n * p.eval (m' : ℚ) := by
          have := congrArg (Polynomial.eval ((m' + 1 : ℕ) : ℚ)) hQ_diff
          simp only [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_add,
            Nat.cast_one, add_sub_cancel_right] at this
          simpa [Nat.cast_add, Nat.cast_one] using this
        have htri : (m' + 1) * m' / 2 = m' * (m' - 1) / 2 + m' := by
          have hm'_ge : 1 ≤ m' := by omega
          have hev : Even (m' * (m' - 1)) := Nat.even_mul_pred_self m'
          have hev2 : Even ((m' + 1) * m') := by
            simpa [mul_comm] using Nat.even_mul_succ_self m'
          obtain ⟨a, ha⟩ := hev
          obtain ⟨b, hb⟩ := hev2
          have hrel : (m' + 1) * m' = m' * (m' - 1) + 2 * m' := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm'_ge
            rw [hk, Nat.add_sub_cancel_left]; ring
          omega
        rw [show n + 1 + (t + 1) = m' + 1 by omega]
        rw [hrecQ, iht, hp_ev (m' + 1) (by omega), hp_ev m' (by omega)]
        simp only [Nat.add_sub_cancel]
        have hQ_eq : Q.eval ((m' + 1 : ℕ) : ℚ) = Q.eval (m' : ℚ) +
            ((2 : ℚ) ^ (n + 2) * p.eval ((m' + 1 : ℕ) : ℚ) -
              3 * (2 : ℚ) ^ n * p.eval (m' : ℚ)) := by linarith
        rw [hQ_eq, htri, pow_add (2 : ℚ) (m' * (m' - 1) / 2) m']
        -- Rewrite all exponents of 2 in terms of m', n, and m'*(m'-1)/2.
        have hexp1 : m' + 1 + (n + 1) - 1 = m' + n + 1 := by omega
        have hexp2 : 2 * (m' + 1) + 2 * (n + 1) - 4 = 2 * m' + 2 * n := by omega
        have hexp3 : m' * (n + 1) = (m' - 1) * (n + 1) + (n + 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m' by omega)
          rw [hk, Nat.add_sub_cancel_left]; ring
        have hexp4 : m' * (n + 1) = m' * n + m' := by ring
        have hexp5 : (m' - 1) * n + (2 * m' + 2 * n) = m' * (n + 1) + m' + n := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m' by omega)
          rw [hk, Nat.add_sub_cancel_left]; ring
        rw [hexp1, hexp2]
        have h1 : (2 : ℚ) ^ (m' + n + 1) * ((2 : ℚ) ^ ((m' - 1) * (n + 1)) *
            (2 : ℚ) ^ (m' * (m' - 1) / 2) * Q.eval (m' : ℚ)) =
            (2 : ℚ) ^ (m' * (n + 1)) * ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') *
              Q.eval (m' : ℚ) := by
          rw [hexp3, pow_add, pow_add, pow_add]; ring
        have h2 : (2 : ℚ) ^ (m' + n + 1) * (2 * ((2 : ℚ) ^ (m' * n) *
            ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') * p.eval ((m' + 1 : ℕ) : ℚ))) =
            (2 : ℚ) ^ (m' * (n + 1)) * ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') *
              ((2 : ℚ) ^ (n + 2) * p.eval ((m' + 1 : ℕ) : ℚ)) := by
          rw [hexp4, pow_add, pow_add, pow_add, pow_add]; ring
        have h3 : 3 * (2 : ℚ) ^ (2 * m' + 2 * n) * ((2 : ℚ) ^ ((m' - 1) * n) *
            (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ)) =
            (2 : ℚ) ^ (m' * (n + 1)) * ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') *
              (3 * (2 : ℚ) ^ n * p.eval (m' : ℚ)) := by
          have hpow : (2 : ℚ) ^ (2 * m' + 2 * n) * (2 : ℚ) ^ ((m' - 1) * n) =
              (2 : ℚ) ^ (m' * (n + 1)) * (2 : ℚ) ^ m' * (2 : ℚ) ^ n := by
            rw [← pow_add, ← pow_add, ← pow_add, add_comm (2 * m' + 2 * n), hexp5]
          calc
            3 * (2 : ℚ) ^ (2 * m' + 2 * n) * ((2 : ℚ) ^ ((m' - 1) * n) *
                (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ))
              = 3 * ((2 : ℚ) ^ (2 * m' + 2 * n) * (2 : ℚ) ^ ((m' - 1) * n)) *
                  (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ) := by ring
            _ = 3 * ((2 : ℚ) ^ (m' * (n + 1)) * (2 : ℚ) ^ m' * (2 : ℚ) ^ n) *
                  (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ) := by rw [hpow]
            _ = _ := by ring
        calc
          (2 : ℚ) ^ (m' + n + 1) * ((2 : ℚ) ^ ((m' - 1) * (n + 1)) *
              (2 : ℚ) ^ (m' * (m' - 1) / 2) * Q.eval (m' : ℚ) +
              2 * ((2 : ℚ) ^ (m' * n) *
                ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') * p.eval ((m' + 1 : ℕ) : ℚ))) -
            3 * (2 : ℚ) ^ (2 * m' + 2 * n) * ((2 : ℚ) ^ ((m' - 1) * n) *
              (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ))
            = (2 : ℚ) ^ (m' + n + 1) * ((2 : ℚ) ^ ((m' - 1) * (n + 1)) *
                (2 : ℚ) ^ (m' * (m' - 1) / 2) * Q.eval (m' : ℚ)) +
              (2 : ℚ) ^ (m' + n + 1) * (2 * ((2 : ℚ) ^ (m' * n) *
                ((2 : ℚ) ^ (m' * (m' - 1) / 2) * (2 : ℚ) ^ m') * p.eval ((m' + 1 : ℕ) : ℚ))) -
              3 * (2 : ℚ) ^ (2 * m' + 2 * n) * ((2 : ℚ) ^ ((m' - 1) * n) *
                (2 : ℚ) ^ (m' * (m' - 1) / 2) * p.eval (m' : ℚ)) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
    -- Since Q(m) ≥ 0 for all large m and Q has degree n + 1 ≥ 1, Q.leadingCoeff > 0.
    have hQ_lc_pos : 0 < Q.leadingCoeff := by
      have hnonneg : ∀ m : ℕ, n + 1 ≤ m → 0 ≤ Q.eval (m : ℚ) := by
        intro m hm
        have hev := hQ_ev m hm
        have hpos : (0 : ℚ) < 2 ^ ((m - 1) * (n + 1)) * 2 ^ (m * (m - 1) / 2) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℚ) (count (ZMod (2 ^ m) × ZMod (2 ^ (n + 1))))]
      have hne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega)
      by_contra hle
      push Not at hle
      have hlt : Q.leadingCoeff < 0 := lt_of_le_of_ne hle hne
      -- For large m, leading term dominates the lower terms.
      let B : ℚ := ∑ i ∈ Finset.range (n + 1), |Q.coeff i|
      let q0 : ℚ := B / (-Q.leadingCoeff)
      let M : ℕ := max (n + 1) (q0.num.toNat + 2)
      have hMn : n + 1 ≤ M := le_max_left _ _
      have hM1 : (1 : ℚ) ≤ M := by
        have : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
        exact this.trans (by exact_mod_cast hMn)
      have hMB : B / (-Q.leadingCoeff) + 1 < M := by
        have hq0_le : q0 ≤ (q0.num.toNat : ℚ) := by
          have hq0_nonneg : 0 ≤ q0 := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by linarith)
          have hnum_nonneg : 0 ≤ q0.num := Rat.num_nonneg.mpr hq0_nonneg
          have hnum_eq' : (q0.num.toNat : ℚ) = (q0.num : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
          rw [hnum_eq']
          conv_lhs => rw [← Rat.num_div_den q0]
          have hden1 : (1 : ℚ) ≤ (q0.den : ℚ) := by exact_mod_cast q0.den_pos
          exact (div_le_iff₀ (by positivity)).mpr
            (le_mul_of_one_le_right (by exact_mod_cast hnum_nonneg) hden1)
        have h2 : (q0.num.toNat : ℚ) + 2 ≤ M := by
          exact_mod_cast le_max_right (n + 1) (q0.num.toNat + 2)
        change B / (-Q.leadingCoeff) ≤ (q0.num.toNat : ℚ) at hq0_le
        linarith
      have hev_M : Q.eval (M : ℚ) =
          Q.leadingCoeff * (M : ℚ) ^ (n + 1) +
            ∑ i ∈ Finset.range (n + 1), Q.coeff i * (M : ℚ) ^ i := by
        rw [Polynomial.eval_eq_sum_range, hQ_deg, Finset.sum_range_succ, Polynomial.leadingCoeff,
          hQ_deg, add_comm]
      have htail : ∑ i ∈ Finset.range (n + 1), Q.coeff i * (M : ℚ) ^ i ≤ B * (M : ℚ) ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow_le : (M : ℚ) ^ i ≤ (M : ℚ) ^ n := pow_le_pow_right₀ hM1 hi'
        have h1 : Q.coeff i * (M : ℚ) ^ i ≤ |Q.coeff i| * (M : ℚ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
      have hBM : B < (-Q.leadingCoeff) * (M : ℚ) := by
        have hneg : 0 < -Q.leadingCoeff := by linarith
        have := (div_lt_iff₀ hneg).mp (show B / (-Q.leadingCoeff) < M by linarith)
        linarith
      have hneg_eval : Q.eval (M : ℚ) < 0 := by
        rw [hev_M]
        have hMp : (0 : ℚ) < (M : ℚ) ^ n := by positivity
        have : B * (M : ℚ) ^ n < (-Q.leadingCoeff) * (M : ℚ) * (M : ℚ) ^ n :=
          mul_lt_mul_of_pos_right hBM hMp
        have hpow_s : (M : ℚ) ^ (n + 1) = (M : ℚ) * (M : ℚ) ^ n := by rw [pow_succ']
        rw [hpow_s]
        linarith
      linarith [hnonneg M hMn]
    exact ⟨Q, hQ_deg, hQ_lc_pos, hQ_ev⟩

/-! ### Part 3: Proof of `count_elementary_prod_zmod_two_pow` (Theorem 4) -/

/-- Number of ordered `k`-tuples of linearly independent vectors in `Fin m → ZMod 2`. -/
private theorem card_ordered_linIndep_zmod2 (m k : ℕ) :
    Nat.card {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v} =
      ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have : Unique {v : Fin 0 → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Fintype.card_unique
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : {v : Fin (k + 1) → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v} ≃
        Σ w : {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v},
          {x : Fin m → ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range w.1)} :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨⟨v ∘ Fin.castSucc, hv.comp _ (Fin.castSucc_injective k)⟩,
           ⟨v (Fin.last k), by
             intro hmem
             have h1 := linearIndependent_iff_notMem_span.mp hv (Fin.last k)
             apply h1
             refine Submodule.span_mono ?_ hmem
             rintro _ ⟨i, rfl⟩
             exact ⟨Fin.castSucc i, ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩, rfl⟩⟩⟩
        invFun := fun ⟨⟨w, hw⟩, ⟨x, hx⟩⟩ =>
          ⟨Fin.snoc w x, by
            rw [Fintype.linearIndependent_iff] at hw ⊢
            intro c hc
            rw [Fin.sum_univ_castSucc] at hc
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
            have hclast : c (Fin.last k) = 0 := by
              by_contra hne
              have hx_eq : x = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • w i := by
                have h1 : c (Fin.last k) • x = -(∑ i : Fin k, c i.castSucc • w i) :=
                  eq_neg_of_add_eq_zero_right hc
                have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
                rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
                rw [h2]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [smul_smul, neg_mul, neg_smul]
              apply hx
              rw [hx_eq]
              exact Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
            rw [hclast, zero_smul, add_zero] at hc
            have hci := hw (fun i => c i.castSucc) hc
            intro i
            refine Fin.lastCases hclast hci i⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨w, hw⟩, ⟨x, hx⟩⟩ => by
          have hw_eq : (⟨(Fin.snoc w x) ∘ Fin.castSucc,
              (by
                have := (show LinearIndependent (ZMod 2) (Fin.snoc w x) by
                  rw [Fintype.linearIndependent_iff] at hw ⊢
                  intro c hc; rw [Fin.sum_univ_castSucc] at hc
                  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
                  have hclast : c (Fin.last k) = 0 := by
                    by_contra hne
                    have hx_eq : x = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • w i := by
                      have h1 : c (Fin.last k) • x = -(∑ i : Fin k, c i.castSucc • w i) :=
                        eq_neg_of_add_eq_zero_right hc
                      have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
                      rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum,
                        ← Finset.sum_neg_distrib] at h2
                      rw [h2]; refine Finset.sum_congr rfl fun i _ => ?_
                      rw [smul_smul, neg_mul, neg_smul]
                    apply hx; rw [hx_eq]
                    exact Submodule.sum_mem _ fun i _ =>
                      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
                  rw [hclast, zero_smul, add_zero] at hc
                  exact Fin.lastCases hclast (hw (fun i => c i.castSucc) hc))
                exact this.comp _ (Fin.castSucc_injective k))⟩ :
              {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v}) = ⟨w, hw⟩ := by
            apply Subtype.ext; funext i; simp [Fin.snoc_castSucc]
          apply Sigma.ext hw_eq
          have htr : ∀ (w' : {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v})
              (hw' : w' = ⟨w, hw⟩)
              (y : {x : Fin m → ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range w'.1)}),
              y.1 = x → HEq y (⟨x, hx⟩ : {x : Fin m →
                ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range w)}) := by
            rintro _ rfl ⟨y, _⟩ h; exact heq_of_eq (Subtype.ext h)
          exact htr _ hw_eq _ (by simp [Fin.snoc_last]) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber (w : {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v}) :
        Fintype.card {x : Fin m → ZMod 2 // x ∉ Submodule.span (ZMod 2) (Set.range w.1)} =
          2 ^ m - 2 ^ k := by
      let U := Submodule.span (ZMod 2) (Set.range w.1)
      have hU_rank : Module.finrank (ZMod 2) U = k := by
        rw [finrank_span_eq_card w.2, Fintype.card_fin]
      have hU_card : Fintype.card U = 2 ^ k := by
        let eU : U ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
          LinearEquiv.ofFinrankEq U (Fin k →
            ZMod 2) (by rw [hU_rank, Module.finrank_pi, Fintype.card_fin])
        rw [Fintype.card_congr eU.toEquiv]; simp [ZMod.card]
      have htot : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
      have hcompl := Fintype.card_subtype_compl (fun x : Fin m → ZMod 2 => x ∈ U)
      rw [hcompl, htot, hU_card]
    simp [hfiber]

/-- Number of complements of a `k`-dimensional subspace `U` of `Fin m → ZMod 2` is
`2 ^ (k * (m - k))`. -/
private theorem card_complements_zmod2 {m k : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hU : Module.finrank (ZMod 2) U = k) :
    Nat.card {V : Submodule (ZMod 2) (Fin m → ZMod 2) // U ⊓ V = ⊥ ∧ U ⊔ V = ⊤} =
      2 ^ (k * (m - k)) := by
  classical
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hW_rank : Module.finrank (ZMod 2) W = m - k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU,
      Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  -- Bijection with linear maps f : W →ₗ[ZMod 2] U via graph V_f = {w + f w | w ∈ W}.
  let mkV (f : W →ₗ[ZMod 2] U) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    LinearMap.range ((Submodule.subtype W) + (Submodule.subtype U).comp f)
  have hmkV_compl (f : W →ₗ[ZMod 2] U) : U ⊓ mkV f = ⊥ ∧ U ⊔ mkV f = ⊤ := by
    constructor
    · rw [eq_bot_iff]
      rintro x ⟨hxU, ⟨w, rfl⟩⟩
      simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.comp_apply] at hxU ⊢
      have hwU : (w : Fin m → ZMod 2) ∈ U := by
        have := U.sub_mem hxU (f w).2
        simpa using this
      have hw0 : (w : Fin m → ZMod 2) = 0 := by
        have hmem : (w : Fin m → ZMod 2) ∈ U ⊓ W := ⟨hwU, w.2⟩
        rw [hUW.inf_eq_bot] at hmem; exact hmem
      have hw' : w = 0 := Subtype.ext hw0
      simp [hw']
    · rw [eq_top_iff]
      intro x _
      have hx : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr ⟨u - (f ⟨w, hw⟩).1, U.sub_mem hu (f ⟨w, hw⟩).2,
        w + (f ⟨w, hw⟩).1, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
      abel
  have hex_compl (V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) // U ⊓ V = ⊥ ∧ U ⊔ V = ⊤})
      (w : W) : ∃! u : U, (w : Fin m → ZMod 2) + (u : Fin m → ZMod 2) ∈ V.1 := by
    have hw : (w : Fin m → ZMod 2) ∈ U ⊔ V.1 := by rw [V.2.2]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hw
    refine ⟨⟨-u, U.neg_mem hu⟩, ?_, ?_⟩
    · have : (w : Fin m → ZMod 2) + (-u) = v := by rw [← huv]; abel
      dsimp only
      rw [this]; exact hv
    · rintro ⟨u', hu'⟩ hwu'
      apply Subtype.ext
      have hdiff : u' - (-u) ∈ U ⊓ V.1 := by
        refine ⟨U.sub_mem hu' (U.neg_mem hu), ?_⟩
        have : u' - (-u) = ((w : Fin m → ZMod 2) + u') - ((w : Fin m → ZMod 2) + (-u)) := by abel
        rw [this]
        exact V.1.sub_mem hwu' (by have : (w : Fin m → ZMod 2) + (-u) = v := by rw [← huv]; abel
                                   rw [this]; exact hv)
      rw [V.2.1] at hdiff
      exact sub_eq_zero.mp hdiff
  let toLin (V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) // U ⊓ V = ⊥ ∧ U ⊔ V = ⊤}) :
      W →ₗ[ZMod 2] U :=
    { toFun := fun w => Classical.choose (hex_compl V w)
      map_add' := fun w₁ w₂ => by
        have h1 := (Classical.choose_spec (hex_compl V w₁)).1
        have h2 := (Classical.choose_spec (hex_compl V w₂)).1
        have hsum : ((w₁ + w₂ : W) : Fin m → ZMod 2) +
            ((Classical.choose (hex_compl V w₁) + Classical.choose (hex_compl V w₂) : U) :
              Fin m → ZMod 2) ∈ V.1 := by
          have := V.1.add_mem h1 h2
          convert this using 1; simp; abel
        exact ((Classical.choose_spec (hex_compl V (w₁ + w₂))).2 _ hsum).symm
      map_smul' := fun c w => by
        have h1 := (Classical.choose_spec (hex_compl V w)).1
        have hsm : ((c • w : W) : Fin m → ZMod 2) +
            ((c • Classical.choose (hex_compl V w) : U) : Fin m → ZMod 2) ∈ V.1 := by
          have := V.1.smul_mem c h1
          convert this using 1; simp [smul_add]
        exact ((Classical.choose_spec (hex_compl V (c • w))).2 _ hsm).symm }
  let e : {V : Submodule (ZMod 2) (Fin m → ZMod 2) // U ⊓ V = ⊥ ∧ U ⊔ V = ⊤} ≃
      (W →ₗ[ZMod 2] U) :=
    { toFun := toLin
      invFun := fun f => ⟨mkV f, hmkV_compl f⟩
      left_inv := fun V => by
        apply Subtype.ext
        ext x
        constructor
        · rintro ⟨w, rfl⟩
          exact (Classical.choose_spec (hex_compl V w)).1
        · intro hxV
          have hx : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
          obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
          refine ⟨⟨w, hw⟩, ?_⟩
          have hwu : (w : Fin m → ZMod 2) + u ∈ V.1 := by rw [add_comm]; exact hxV
          have heq : toLin V ⟨w, hw⟩ = ⟨u, hu⟩ :=
            ((Classical.choose_spec (hex_compl V ⟨w, hw⟩)).2 ⟨u, hu⟩ hwu).symm
          change (w : Fin m → ZMod 2) + (toLin V ⟨w, hw⟩ : Fin m → ZMod 2) = u + w
          rw [heq]; abel
      right_inv := fun f => by
        apply LinearMap.ext; intro w
        have hfw : (w : Fin m → ZMod 2) + (f w : Fin m → ZMod 2) ∈ mkV f := ⟨w, rfl⟩
        exact ((Classical.choose_spec (hex_compl ⟨mkV f, hmkV_compl f⟩ w)).2 (f w) hfw).symm }
  rw [Nat.card_congr e]
  let eW : W ≃ₗ[ZMod 2] (Fin (m - k) → ZMod 2) :=
    LinearEquiv.ofFinrankEq W (Fin (m - k) →
      ZMod 2) (by rw [hW_rank, Module.finrank_pi, Fintype.card_fin])
  let eU : U ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearEquiv.ofFinrankEq U (Fin k → ZMod 2) (by rw [hU, Module.finrank_pi, Fintype.card_fin])
  let eHom : (W →ₗ[ZMod 2] U) ≃ (Fin (m - k) → (Fin k → ZMod 2)) :=
    { toFun := fun f i => eU (f (eW.symm (Pi.single i 1)))
      invFun := fun g =>
        { toFun := fun w => eU.symm (∑ i : Fin (m - k), (eW w i) • g i)
          map_add' := fun w₁ w₂ => by
            simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r w => by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
              RingHom.id_apply] }
      left_inv := fun f => by
        apply LinearMap.ext; intro w
        apply eU.injective
        have hw : w = ∑ i : Fin (m - k), (eW w i) • eW.symm (Pi.single i 1) := by
          apply eW.injective
          rw [map_sum]
          simp_rw [map_smul, LinearEquiv.apply_symm_apply]
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
        conv_rhs => rw [hw, map_sum, map_sum]
        simp_rw [map_smul]
      right_inv := fun g => by
        funext i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Pi.single_apply,
          ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] }
  rw [Nat.card_congr eHom, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul]

/-- A finite subset `S ⊆ Fin m → ZMod 2` is a perfect cover iff `S.card = m` and `S` is linearly
independent over `ZMod 2`. -/
private theorem isPerfectCover_elem_iff_linIndep {m : ℕ} (S : Finset (Fin m → ZMod 2)) :
    IsPerfectCover S ↔
      S.card = m ∧ LinearIndependent (ZMod 2) (fun x : S => (x : Fin m → ZMod 2)) := by
  classical
  have hG : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  rw [isPerfectCover_iff_card_and_inj hG]
  constructor
  · rintro ⟨hcard, hinj⟩
    refine ⟨hcard, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let I : Finset S := Finset.univ.filter fun j : S => g j ≠ 0
    have hsum : ∑ j ∈ I, (j : Fin m → ZMod 2) = 0 := by
      rw [← hg]
      have hterm (j : S) : g j • (j : Fin m → ZMod 2) =
          if g j ≠ 0 then (j : Fin m → ZMod 2) else 0 := by
        have hgj : g j = 0 ∨ g j = 1 := by
          have := (g j).val_lt
          rcases (by omega : (g j).val = 0 ∨ (g j).val = 1) with h0 | h1
          · left; rw [← ZMod.natCast_zmod_val (g j), h0, Nat.cast_zero]
          · right; rw [← ZMod.natCast_zmod_val (g j), h1, Nat.cast_one]
        rcases hgj with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hterm, ← Finset.sum_filter]
      rfl
    have hI0 : I = ∅ := hinj (hsum.trans (Finset.sum_empty).symm)
    by_contra hi
    have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp [hI0] at hmem
  · rintro ⟨hcard, hli⟩
    refine ⟨hcard, fun I J hIJ => ?_⟩
    dsimp only at hIJ
    let g : S → ZMod 2 := fun i => (if i ∈ I then 1 else 0) - (if i ∈ J then 1 else 0)
    have hsum : ∑ i : S, g i • (i : Fin m → ZMod 2) = 0 := by
      have hterm (i : S) : g i • (i : Fin m → ZMod 2) =
          (if i ∈ I then (i : Fin m → ZMod 2) else 0) -
            (if i ∈ J then (i : Fin m → ZMod 2) else 0) := by
        simp only [g, sub_smul]; split_ifs <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hIJ, sub_self]
    have hg0 := Fintype.linearIndependent_iff.mp hli g hsum
    ext i
    have hi := hg0 i
    simp only [g] at hi
    by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [h1, h2] at hi ⊢

private theorem count_elem_mul_factorial (m : ℕ) :
    count (Fin m → ZMod 2) * m.factorial = ∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i) := by
  classical
  rw [← card_ordered_linIndep_zmod2 m m, count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let e : {v : Fin m → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v} ≃
      {S : Finset (Fin m → ZMod 2) // IsPerfectCover S} × Equiv.Perm (Fin m) :=
    { toFun := fun ⟨v, hv⟩ =>
        have hcard : (Finset.univ.image v).card = m := by
          rw [Finset.card_image_of_injective _ hv.injective, Finset.card_univ, Fintype.card_fin]
        have hcov : IsPerfectCover (Finset.univ.image v) := by
          rw [isPerfectCover_elem_iff_linIndep]
          refine ⟨hcard, ?_⟩
          let eS : (Finset.univ.image v) ≃ Fin m :=
            (Equiv.ofBijective (fun i : Fin m => (⟨v i,
              Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ :
                Finset.univ.image v))
              ⟨fun i j h => hv.injective (congrArg Subtype.val h),
               fun ⟨x, hx⟩ => by
                 obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
                 exact ⟨i, rfl⟩⟩).symm
          have hcomp : (fun x : Finset.univ.image v => (x : Fin m → ZMod 2)) = v ∘ eS := by
            funext x
            have h1 := congrArg Subtype.val (eS.symm_apply_apply x)
            exact h1.symm
          rw [hcomp]
          exact hv.comp eS eS.injective
        -- Canonical bijection from Fin m to S = image v, composed with v⁻¹ gives a perm.
        let can : Fin m ≃ (Finset.univ.image v : Finset (Fin m → ZMod 2)) :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        let vEquiv : Fin m ≃ (Finset.univ.image v : Finset (Fin m → ZMod 2)) :=
          Equiv.ofBijective (fun i : Fin m => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
            ⟨fun i j h => hv.injective (congrArg Subtype.val h),
             fun ⟨x, hx⟩ => by
               obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
               exact ⟨i, rfl⟩⟩
        (⟨Finset.univ.image v, hcov⟩, vEquiv.trans can.symm)
      invFun := fun ⟨⟨S, hS⟩, σ⟩ =>
        have hcard : S.card = m := (isPerfectCover_elem_iff_linIndep S).mp hS |>.1
        have hli : LinearIndependent (ZMod 2) (fun x : S => (x : Fin m → ZMod 2)) :=
          (isPerfectCover_elem_iff_linIndep S).mp hS |>.2
        let can : Fin m ≃ S :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        ⟨fun i => (can (σ i)).1, hli.comp (can ∘ σ) (can.injective.comp σ.injective)⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        funext i
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      right_inv := fun ⟨⟨S, hS⟩, σ⟩ => by
        have hcard : S.card = m := (isPerfectCover_elem_iff_linIndep S).mp hS |>.1
        let can : Fin m ≃ S :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        have himg : Finset.univ.image (fun i => (can (σ i)).1) = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (can (σ i)).2,
            fun hx => ⟨σ.symm (can.symm ⟨x, hx⟩), by simp⟩⟩
        apply Prod.ext
        · exact Subtype.ext himg
        · -- Equality of permutations after transport along himg.
          ext i
          have hcan_eq : ∀ (S' : Finset (Fin m → ZMod 2)) (hS' : S'.card = m) (heq : S' = S)
              (x : S'),
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS']) x) =
                (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
                  (⟨x.1, heq ▸ x.2⟩ : S)) := by
            rintro _ _ rfl _; rfl
          dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.symm_symm]
          rw [hcan_eq _ (by rw [himg, hcard]) himg]
          exact congrArg Fin.val
            ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).apply_symm_apply (σ i)) }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin]

/-- Affine independence of a finite subset `A ⊆ Fin m → ZMod 2` of size `k + 1`. -/
private def IsAffIndep {m : ℕ} (A : Finset (Fin m → ZMod 2)) : Prop :=
  ∃ v₀ ∈ A, LinearIndependent (ZMod 2) (fun v : (A.erase v₀) => (v : Fin m → ZMod 2) + v₀)

private theorem isAffIndep_iff_forall {m : ℕ} {A : Finset (Fin m → ZMod 2)} (v₀ : Fin m → ZMod 2)
    (hv₀ : v₀ ∈ A) :
    IsAffIndep A ↔
      LinearIndependent (ZMod 2) (fun v : (A.erase v₀) => (v : Fin m → ZMod 2) + v₀) := by
  classical
  constructor
  · rintro ⟨w₀, hw₀, hli⟩
    by_cases h : w₀ = v₀
    · subst h; exact hli
    · rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      -- Rewrite ∑_{v ∈ A \ {v₀}} c_v (v + v₀) = 0 in terms of {w + w₀ | w ∈ A \ {w₀}}.
      let s : ZMod 2 := ∑ v : A.erase v₀, c v
      have hv₀_mem : v₀ ∈ A.erase w₀ := Finset.mem_erase.mpr ⟨Ne.symm h, hv₀⟩
      let d : A.erase w₀ → ZMod 2 := fun u =>
        if hu : u.1 = v₀ then s else c ⟨u.1, Finset.mem_erase.mpr ⟨hu, (Finset.mem_erase.mp u.2).2⟩⟩
      have hd_sum : ∑ u : A.erase w₀, d u • (u.1 + w₀) = 0 := by
        have htwo (x : Fin m → ZMod 2) : x + x = 0 := by
          funext j; change x j + x j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        have hsum_v : ∑ v : A.erase v₀, c v • (v.1 + v₀) =
            (∑ v : A.erase v₀, c v • v.1) + s • v₀ := by
          simp only [s, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
        have hsum_u : ∑ u : A.erase w₀, d u • (u.1 + w₀) =
            (∑ u : A.erase w₀, d u • u.1) + (∑ u : A.erase w₀, d u) • w₀ := by
          simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul]
        have hd_tot : ∑ u : A.erase w₀, d u = c ⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v₀, hv₀_mem⟩ : A.erase w₀))]
          have hrest : ∑ u ∈ Finset.univ.erase (⟨v₀, hv₀_mem⟩ : A.erase w₀), d u =
              ∑ v ∈ Finset.univ.erase (⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ : A.erase v₀), c v := by
            refine Finset.sum_bij (fun u hu => ⟨u.1, Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp hu).1 (Subtype.ext heq),
                  (Finset.mem_erase.mp u.2).2⟩⟩)
              (fun u _ => Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val heq),
                  Finset.mem_univ _⟩)
              (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj heq))
              (fun v hv => ⟨⟨v.1, Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp hv).1 (Subtype.ext heq),
                  (Finset.mem_erase.mp v.2).2⟩⟩,
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp v.2).1 (congrArg
                  Subtype.val heq),
                  Finset.mem_univ _⟩, rfl⟩)
              (fun u hu => by
                have hne : u.1 ≠ v₀ := fun heq => (Finset.mem_erase.mp hu).1 (Subtype.ext heq)
                simp [d, hne])
          rw [hrest]
          have hs_split : s = c ⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ +
              ∑ v ∈ Finset.univ.erase (⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ : A.erase v₀), c v :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
          have hd0 : d ⟨v₀, hv₀_mem⟩ = s := by simp [d]
          rw [hd0, hs_split]
          have h2x (x : ZMod 2) : x + x = 0 := by
            rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
          calc
            (c ⟨w₀, _⟩ + ∑ v ∈ _, c v) + ∑ v ∈ _, c v
              = c ⟨w₀, _⟩ + ((∑ v ∈ _, c v) + ∑ v ∈ _, c v) := add_assoc _ _ _
            _ = c ⟨w₀, _⟩ := by rw [h2x, add_zero]
        have hdu_sum : ∑ u : A.erase w₀, d u • u.1 =
            s • v₀ + ∑ v ∈ Finset.univ.erase (⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ : A.erase v₀),
              c v • v.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v₀, hv₀_mem⟩ : A.erase w₀))]
          congr 1
          · simp [d]
          · refine Finset.sum_bij (fun u hu => ⟨u.1, Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp hu).1 (Subtype.ext heq),
                  (Finset.mem_erase.mp u.2).2⟩⟩)
              (fun u _ => Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val heq),
                  Finset.mem_univ _⟩)
              (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj heq))
              (fun v hv => ⟨⟨v.1, Finset.mem_erase.mpr
                ⟨fun heq => (Finset.mem_erase.mp hv).1 (Subtype.ext heq),
                  (Finset.mem_erase.mp v.2).2⟩⟩,
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp v.2).1 (congrArg
                  Subtype.val heq),
                  Finset.mem_univ _⟩, rfl⟩)
              (fun u hu => by
                have hne : u.1 ≠ v₀ := fun heq => (Finset.mem_erase.mp hu).1 (Subtype.ext heq)
                simp [d, hne])
        rw [hsum_u, hd_tot, hdu_sum]
        rw [hsum_v, ← Finset.add_sum_erase _ _
          (Finset.mem_univ (⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ : A.erase v₀))] at hc
        convert hc using 1; abel
      have hd0 := hli d hd_sum
      intro v
      by_cases hvw : v.1 = w₀
      · have htot : ∑ u : A.erase w₀, d u = 0 := Finset.sum_eq_zero fun u _ => hd0 u
        -- Since d u = 0 for all u ≠ v₀, c v = 0 for all v ≠ w₀, and s = d v₀ = 0, so c w₀ = 0.
        have hs0 : s = 0 := by simpa [d] using hd0 ⟨v₀, hv₀_mem⟩
        have hother : ∀ u ∈ Finset.univ.erase (⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ : A.erase v₀),
            c u = 0 := by
          intro u hu
          have huw : u.1 ≠ w₀ := fun heq => (Finset.mem_erase.mp hu).1 (Subtype.ext heq)
          have huv : u.1 ≠ v₀ := (Finset.mem_erase.mp u.2).1
          have := hd0 ⟨u.1, Finset.mem_erase.mpr ⟨huw, (Finset.mem_erase.mp u.2).2⟩⟩
          simpa [d, huv] using this
        have hs_eq : s = c ⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ := by
          dsimp only [s]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _), Finset.sum_eq_zero hother, add_zero]
        have hv_eq : v = ⟨w₀, Finset.mem_erase.mpr ⟨h, hw₀⟩⟩ := Subtype.ext hvw
        rw [hv_eq, ← hs_eq, hs0]
      · have := hd0 ⟨v.1, Finset.mem_erase.mpr ⟨hvw, (Finset.mem_erase.mp v.2).2⟩⟩
        have hvv : v.1 ≠ v₀ := (Finset.mem_erase.mp v.2).1
        simpa [d, hvv] using this
  · intro h; exact ⟨v₀, hv₀, h⟩

/-- The direction subspace `U(A) = span {v + v₀ | v ∈ A}` of a nonempty set `A ⊆ Fin m → ZMod 2`. -/
private def dirSubspace {m : ℕ} (A : Finset (Fin m → ZMod 2)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) {x | ∃ v ∈ A, ∃ w ∈ A, x = v + w}

private theorem dirSubspace_eq_span_base {m : ℕ} {A : Finset (Fin m → ZMod 2)}
    {v₀ : Fin m → ZMod 2} (hv₀ : v₀ ∈ A) :
    dirSubspace A = Submodule.span (ZMod 2) {x | ∃ v ∈ A.erase v₀, x = v + v₀} := by
  apply le_antisymm
  · rw [dirSubspace, Submodule.span_le]
    rintro x ⟨v, hv, w, hw, rfl⟩
    have hmem (u : Fin m → ZMod 2) (hu : u ∈ A) :
        u + v₀ ∈ Submodule.span (ZMod 2) {x | ∃ y ∈ A.erase v₀, x = y + v₀} := by
      by_cases huv : u = v₀
      · subst huv
        have h0 : u + u = 0 := by
          funext j; change u j + u j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, rfl⟩
    have hsum : v + w = (v + v₀) + (w + v₀) := by
      funext j; change v j + w j = (v j + v₀ j) + (w j + v₀ j)
      have h2 : v₀ j + v₀ j = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      calc v j + w j = v j + w j + (v₀ j + v₀ j) := by rw [h2, add_zero]
        _ = (v j + v₀ j) + (w j + v₀ j) := by ring
    rw [hsum]
    exact Submodule.add_mem _ (hmem v hv) (hmem w hw)
  · rw [dirSubspace, Submodule.span_le]
    rintro x ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨v, (Finset.mem_erase.mp hv).2, v₀, hv₀, rfl⟩

/-- Number of affinely independent subsets of `Fin m → ZMod 2` of size `k + 1`, times `(k + 1)!`,
equals `2 ^ m * ∏ i ∈ range k, (2 ^ m - 2 ^ i)`. -/
private theorem card_affIndep_mul_factorial (m k : ℕ) :
    Nat.card {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A} *
        (k + 1).factorial =
      2 ^ m * ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) := by
  classical
  rw [Nat.card_eq_fintype_card]
  -- Count ordered (k+1)-tuples (v₀, v₁, ..., v_k) with v₁+v₀, ..., v_k+v₀ linearly independent.
  let Ord := {v : Fin (k + 1) → (Fin m → ZMod 2) //
      LinearIndependent (ZMod 2) (fun i : Fin k => v i.succ + v 0)}
  have hOrd_card : Fintype.card Ord = 2 ^ m * ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) := by
    let e1 : Ord ≃ (Fin m → ZMod 2) ×
        {w : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) w} :=
      { toFun := fun ⟨v, hv⟩ => (v 0, ⟨fun i => v i.succ + v 0, hv⟩)
        invFun := fun ⟨v₀, ⟨w, hw⟩⟩ =>
          ⟨Fin.cons (α := fun _ => Fin m → ZMod 2) v₀ (fun i => w i + v₀), by
            have heq : (fun i : Fin k =>
                Fin.cons (α := fun _ => Fin m → ZMod 2) v₀ (fun j => w j + v₀) i.succ +
                Fin.cons (α := fun _ => Fin m → ZMod 2) v₀ (fun j => w j + v₀) 0) = w := by
              funext i j
              simp only [Fin.cons_succ, Fin.cons_zero, Pi.add_apply]
              have h2 : v₀ j + v₀ j = 0 := by
                rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
              calc w i j + v₀ j + v₀ j = w i j + (v₀ j + v₀ j) := add_assoc _ _ _
                _ = w i j := by rw [h2, add_zero]
            exact heq.symm ▸ hw⟩
        left_inv := fun ⟨v, _⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases (by simp) (fun j => ?_) i
          funext t
          simp only [Fin.cons_succ, Pi.add_apply]
          have h2 : v 0 t + v 0 t = 0 := by
            rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
          calc v j.succ t + v 0 t + v 0 t = v j.succ t + (v 0 t + v 0 t) := add_assoc _ _ _
            _ = v j.succ t := by rw [h2, add_zero]
        right_inv := fun ⟨v₀, ⟨w, _⟩⟩ => by
          apply Prod.ext
          · simp
          · apply Subtype.ext; funext i t
            simp only [Fin.cons_succ, Fin.cons_zero, Pi.add_apply]
            have h2 : v₀ t + v₀ t = 0 := by
              rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
            calc w i t + v₀ t + v₀ t = w i t + (v₀ t + v₀ t) := add_assoc _ _ _
              _ = w i t := by rw [h2, add_zero] }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e1, Nat.card_prod,
      card_ordered_linIndep_zmod2, Nat.card_eq_fintype_card]
    simp [ZMod.card]
  rw [← hOrd_card]
  -- Bijection Ord ≃ {A // A.card = k + 1 ∧ IsAffIndep A} × Perm (Fin (k + 1)).
  have hOrd_inj (v : Ord) : Function.Injective v.1 := by
    intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · exact hi.trans hj.symm
      · exfalso
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        let j' : Fin k := ⟨j.val - 1, by omega⟩
        have hjsucc : j'.succ = j := Fin.ext (by rw [Fin.val_succ]; dsimp only [j']; omega)
        have h0 : v.1 j'.succ + v.1 0 = 0 := by
          rw [hjsucc, ← hij, hi]; funext t; change v.1 0 t + v.1 0 t = 0
          rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        exact v.2.ne_zero j' h0
    · by_cases hj : j = 0
      · exfalso
        have hipos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
        let i' : Fin k := ⟨i.val - 1, by omega⟩
        have hisucc : i'.succ = i := Fin.ext (by rw [Fin.val_succ]; dsimp only [i']; omega)
        have h0 : v.1 i'.succ + v.1 0 = 0 := by
          rw [hisucc, hij, hj]; funext t; change v.1 0 t + v.1 0 t = 0
          rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        exact v.2.ne_zero i' h0
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        let i' : Fin k := ⟨i.val - 1, by omega⟩
        let j' : Fin k := ⟨j.val - 1, by omega⟩
        have hisucc : i'.succ = i := Fin.ext (by rw [Fin.val_succ]; dsimp only [i']; omega)
        have hjsucc : j'.succ = j := Fin.ext (by rw [Fin.val_succ]; dsimp only [j']; omega)
        have h1 : v.1 i'.succ + v.1 0 = v.1 j'.succ + v.1 0 := by
          rw [hisucc, hjsucc, hij]
        rw [← hisucc, ← hjsucc, v.2.injective h1]
  let e2 : Ord ≃ {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A} ×
      Equiv.Perm (Fin (k + 1)) :=
    { toFun := fun v =>
        let A := Finset.univ.image v.1
        have hcard : A.card = k + 1 := by
          rw [Finset.card_image_of_injective _ (hOrd_inj v), Finset.card_univ, Fintype.card_fin]
        have hv0 : v.1 0 ∈ A := Finset.mem_image_of_mem v.1 (Finset.mem_univ 0)
        have haff : IsAffIndep A := by
          refine ⟨v.1 0, hv0, ?_⟩
          let eA : (A.erase (v.1 0)) ≃ Fin k :=
            (Equiv.ofBijective (fun i : Fin k => (⟨v.1 i.succ, Finset.mem_erase.mpr
                ⟨fun h => Fin.succ_ne_zero i (hOrd_inj v h),
                  Finset.mem_image_of_mem v.1 (Finset.mem_univ _)⟩⟩ : A.erase (v.1 0)))
              ⟨fun i j h => Fin.succ_injective _ (hOrd_inj v (Subtype.mk.inj h)),
               fun ⟨x, hx⟩ => by
                 obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
                 obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
                 have hi0 : i ≠ 0 := fun h => hxne (by rw [h])
                 have hival : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
                 refine ⟨⟨i.val - 1, by omega⟩, Subtype.ext ?_⟩
                 change v.1 (Fin.succ ⟨i.val - 1, by omega⟩) = v.1 i
                 exact congrArg v.1 (Fin.ext (by rw [Fin.val_succ]; dsimp only; omega))⟩).symm
          have hcomp : (fun x : A.erase (v.1 0) => x.1 + v.1 0) =
              (fun i : Fin k => v.1 i.succ + v.1 0) ∘ eA := by
            funext x
            have h1 := congrArg Subtype.val (eA.symm_apply_apply x)
            simp only [Function.comp_apply]
            exact congrArg (· + v.1 0) h1.symm
          rw [hcomp]
          exact v.2.comp eA eA.injective
        let can : Fin (k + 1) ≃ A :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        let vEquiv : Fin (k + 1) ≃ A :=
          Equiv.ofBijective (fun i => ⟨v.1 i, Finset.mem_image_of_mem v.1 (Finset.mem_univ i)⟩)
            ⟨fun i j h => hOrd_inj v (Subtype.mk.inj h),
             fun ⟨x, hx⟩ => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
        (⟨A, hcard, haff⟩, vEquiv.trans can.symm)
      invFun := fun ⟨⟨A, hcard, haff⟩, σ⟩ =>
        let can : Fin (k + 1) ≃ A :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        let v : Fin (k + 1) → (Fin m → ZMod 2) := fun i => (can (σ i)).1
        have hli0 := (isAffIndep_iff_forall (v 0) (can (σ 0)).2).mp haff
        let f : Fin k → A.erase (v 0) := fun i =>
          ⟨v i.succ, Finset.mem_erase.mpr
            ⟨fun h => Fin.succ_ne_zero i (σ.injective (can.injective (Subtype.ext h))),
              (can (σ i.succ)).2⟩⟩
        have hf_inj : Function.Injective f := fun i j h =>
          Fin.succ_injective _ (σ.injective (can.injective (Subtype.ext (Subtype.mk.inj h))))
        ⟨v, hli0.comp f hf_inj⟩
      left_inv := fun v => by
        apply Subtype.ext; funext i
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      right_inv := fun ⟨⟨A, hcard, haff⟩, σ⟩ => by
        let can : Fin (k + 1) ≃ A :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        have himg : Finset.univ.image (fun i => (can (σ i)).1) = A := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (can (σ i)).2,
            fun hx => ⟨σ.symm (can.symm ⟨x, hx⟩), by simp⟩⟩
        apply Prod.ext
        · exact Subtype.ext himg
        · ext i
          have hcan_eq : ∀ (A' : Finset (Fin m → ZMod 2)) (hA' : A'.card = k + 1) (heq : A' = A)
              (x : A'),
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA']) x) =
                (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
                  (⟨x.1, heq ▸ x.2⟩ : A)) := by
            rintro _ _ rfl _; rfl
          dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.symm_symm]
          rw [hcan_eq _ (by rw [himg, hcard]) himg]
          exact congrArg Fin.val
            ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).apply_symm_apply (σ i)) }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e2, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (k + 1))), Fintype.card_perm, Fintype.card_fin]

/-- Bijection between subsets of an affinely independent set `A` of size `k + 1` of fixed parity
and the coset of `dirSubspace A`. -/
private theorem affIndep_subset_sums_bijective {m k : ℕ} {A : Finset (Fin m → ZMod 2)}
    (_hcard : A.card = k + 1) (haff : IsAffIndep A) {v₀ : Fin m → ZMod 2} (hv₀ : v₀ ∈ A) :
    (∀ u ∈ dirSubspace A, ∃! I : Finset A, Even I.card ∧ ∑ x ∈ I, (x : Fin m → ZMod 2) = u) ∧
    (∀ u ∈ dirSubspace A, ∃! I : Finset A, Odd I.card ∧ ∑ x ∈ I, (x : Fin m →
      ZMod 2) = v₀ + u) := by
  classical
  have hli := (isAffIndep_iff_forall v₀ hv₀).mp haff
  have hdir := dirSubspace_eq_span_base hv₀
  -- Every element of dirSubspace A is uniquely ∑_{x ∈ J} (x + v₀) for J ⊆ A.erase v₀.
  have huniq_J : ∀ u ∈ dirSubspace A,
      ∃! J : Finset (A.erase v₀), ∑ x ∈ J, (x.1 + v₀) = u := by
    intro u hu
    rw [hdir] at hu
    have hrange : {x | ∃ v ∈ A.erase v₀, x = v + v₀} =
        Set.range (fun x : A.erase v₀ => x.1 + v₀) := by
      ext y; simp [eq_comm]
    rw [hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, hc⟩ := hu
    let J : Finset (A.erase v₀) := Finset.univ.filter fun x => c x ≠ 0
    have hJ : ∑ x ∈ J, (x.1 + v₀) = u := by
      rw [← hc, Finsupp.sum_fintype c (fun i a => a • (i.1 + v₀)) (fun _ => zero_smul _ _)]
      have hterm (x : A.erase v₀) : c x • (x.1 + v₀) =
          if c x ≠ 0 then x.1 + v₀ else 0 := by
        have hcx : c x = 0 ∨ c x = 1 := by
          have := (c x).val_lt
          rcases (by omega : (c x).val = 0 ∨ (c x).val = 1) with h0 | h1
          · left; rw [← ZMod.natCast_zmod_val (c x), h0, Nat.cast_zero]
          · right; rw [← ZMod.natCast_zmod_val (c x), h1, Nat.cast_one]
        rcases hcx with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hterm, ← Finset.sum_filter]
      rfl
    refine ⟨J, hJ, fun J' hJ' => ?_⟩
    let d : A.erase v₀ → ZMod 2 := fun x => (if x ∈ J' then 1 else 0) - (if x ∈ J then 1 else 0)
    have hd_sum : ∑ x : A.erase v₀, d x • (x.1 + v₀) = 0 := by
      have hterm (x : A.erase v₀) : d x • (x.1 + v₀) =
          (if x ∈ J' then x.1 + v₀ else 0) - (if x ∈ J then x.1 + v₀ else 0) := by
        simp only [d, sub_smul]; split_ifs <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hJ', hJ, sub_self]
    have hd0 := Fintype.linearIndependent_iff.mp hli d hd_sum
    ext x
    have hx := hd0 x
    simp only [d] at hx
    by_cases h1 : x ∈ J' <;> by_cases h2 : x ∈ J <;> simp [h1, h2] at hx ⊢
  -- Helper: mapping J ⊆ A.erase v₀ to I ⊆ A of chosen parity (even if b = false, odd if b = true).
  have h2x (x : Fin m → ZMod 2) : x + x = 0 := by
    funext j; change x j + x j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hsum_J_eq (J : Finset (A.erase v₀)) :
      ∑ x ∈ J, (x.1 + v₀) =
        (∑ x ∈ J, x.1) + (if Odd J.card then v₀ else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    funext j
    simp only [Pi.mul_apply, Pi.natCast_apply]
    rcases Nat.even_or_odd J.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬ Odd J.card := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      simp only [hnot, ↓reduceIte, Pi.zero_apply]
      rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_mul]
    · have hodd : Odd J.card := ⟨r, hr⟩
      simp only [hodd, ↓reduceIte]
      rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
        zero_add, Nat.cast_one, one_mul]
  have hJ_to_I (b : Bool) (u : Fin m → ZMod 2) (hu : u ∈ dirSubspace A) :
      ∃! I : Finset A, (Odd I.card ↔ b = true) ∧
        ∑ x ∈ I, (x : Fin m → ZMod 2) = (if b then v₀ else 0) + u := by
    obtain ⟨J, hJu, hJuniq⟩ := huniq_J u hu
    let J_A : Finset A := J.map ⟨fun x => ⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
    have hv₀_not : (⟨v₀, hv₀⟩ : A) ∉ J_A := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx)
    let I₀ : Finset A :=
      if (Odd J.card ↔ b = true) then J_A else insert ⟨v₀, hv₀⟩ J_A
    have hI₀_par : Odd I₀.card ↔ b = true := by
      dsimp only [I₀]
      split_ifs with hp
      · rw [Finset.card_map]; exact hp
      · rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_map, Nat.odd_add_one]
        cases b <;> simp at hp ⊢ <;> omega
    have hI₀_sum : ∑ x ∈ I₀, (x : Fin m → ZMod 2) = (if b then v₀ else 0) + u := by
      rw [← hJu, hsum_J_eq]
      by_cases hp : Odd J.card ↔ b = true
      · simp only [I₀, hp, ↓reduceIte, J_A, Finset.sum_map]
        cases b
        · simp only [Bool.false_eq_true, iff_false] at hp
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]; rfl
        · simp only [iff_true] at hp
          simp only [↓reduceIte]
          calc ∑ x ∈ J, x.1 = ∑ x ∈ J, x.1 + (v₀ + v₀) := by rw [h2x, add_zero]
            _ = v₀ + (∑ x ∈ J, x.1 + v₀) := by abel
      · simp only [I₀, hp, ↓reduceIte, Finset.sum_insert hv₀_not, J_A, Finset.sum_map]
        cases b
        · simp only [Bool.false_eq_true, iff_false, not_not] at hp
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hp]; abel
        · simp only [iff_true] at hp
          simp only [↓reduceIte, hp, add_zero]; rfl
    refine ⟨I₀, ⟨hI₀_par, hI₀_sum⟩, fun I ⟨hIpar, hIsum⟩ => ?_⟩
    -- Extract J' = I \ {v₀} and show J' = J.
    let J' : Finset (A.erase v₀) :=
      Finset.univ.filter fun x => (⟨x.1, (Finset.mem_erase.mp x.2).2⟩ : A) ∈ I
    have hI_split : I = (if (⟨v₀, hv₀⟩ : A) ∈ I then insert ⟨v₀, hv₀⟩ else id)
        (J'.map ⟨fun x => ⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩) := by
      ext ⟨x, hx⟩
      by_cases hxv : x = v₀
      · subst hxv
        by_cases hm : (⟨x, hv₀⟩ : A) ∈ I
        · simp [hm]
        · simp only [hm, ↓reduceIte, id_eq, Finset.mem_map, false_iff, not_exists, not_and]
          intro y _ hy
          exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val hy)
      · by_cases hm : (⟨v₀, hv₀⟩ : A) ∈ I
        · simp only [hm, ↓reduceIte, Finset.mem_insert, Subtype.mk.injEq, hxv, false_or,
            Finset.mem_map, J', Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩, h, rfl⟩,
            fun ⟨_, h, heq⟩ => heq ▸ h⟩
        · simp only [hm, ↓reduceIte, id_eq, Finset.mem_map, J', Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩, h, rfl⟩,
            fun ⟨_, h, heq⟩ => heq ▸ h⟩
    have hv₀_not' : (⟨v₀, hv₀⟩ : A) ∉ J'.map ⟨fun x => ⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx)
    have hJ'_sum : ∑ x ∈ J', (x.1 + v₀) = u := by
      rw [hsum_J_eq]
      have hIs : ∑ x ∈ I, (x : Fin m → ZMod 2) =
          (if (⟨v₀, hv₀⟩ : A) ∈ I then v₀ else 0) + ∑ x ∈ J', x.1 := by
        conv_lhs => rw [hI_split]
        split_ifs with hm
        · rw [Finset.sum_insert hv₀_not', Finset.sum_map]; rfl
        · rw [id_eq, Finset.sum_map, zero_add]; rfl
      have hIc : I.card = (if (⟨v₀, hv₀⟩ : A) ∈ I then 1 else 0) + J'.card := by
        conv_lhs => rw [hI_split]
        split_ifs with hm
        · rw [Finset.card_insert_of_notMem hv₀_not', Finset.card_map]; omega
        · simp
      rw [hIs] at hIsum
      have hpar_eq : (if (⟨v₀, hv₀⟩ : A) ∈ I then v₀ else 0) +
          (if b then v₀ else 0) = if Odd J'.card then v₀ else 0 := by
        by_cases hm : (⟨v₀, hv₀⟩ : A) ∈ I <;> cases b <;> simp only [hm, ↓reduceIte] at hIc hIpar ⊢
        · simp only [Bool.false_eq_true, iff_false] at hIpar
          have : Odd J'.card := by rw [Nat.odd_iff] at hIpar ⊢; omega
          simp [this, add_zero]
        · simp only [iff_true] at hIpar
          have : ¬ Odd J'.card := by rw [Nat.odd_iff] at hIpar ⊢; omega
          simp [this, h2x]
        · simp only [Bool.false_eq_true, iff_false] at hIpar
          have : ¬ Odd J'.card := by rw [Nat.odd_iff] at hIpar ⊢; omega
          simp [this]
        · simp only [iff_true] at hIpar
          have : Odd J'.card := by rw [Nat.odd_iff] at hIpar ⊢; omega
          simp [this]
      calc ∑ x ∈ J', x.1 + (if Odd J'.card then v₀ else 0)
        _ = ∑ x ∈ J', x.1 + ((if (⟨v₀, hv₀⟩ : A) ∈ I then v₀ else 0) +
              (if b then v₀ else 0)) := by rw [hpar_eq]
        _ = ((if (⟨v₀, hv₀⟩ : A) ∈ I then v₀ else 0) + ∑ x ∈ J', x.1) +
              (if b then v₀ else 0) := by abel
        _ = ((if b then v₀ else 0) + u) + (if b then v₀ else 0) := by rw [hIsum]
        _ = u + ((if b then v₀ else 0) + (if b then v₀ else 0)) := by abel
        _ = u := by cases b <;> simp [h2x]
    have hJ'_eq : J' = J := hJuniq J' hJ'_sum
    have hI_card_eq : (⟨v₀, hv₀⟩ : A) ∈ I ↔ ¬ (Odd J.card ↔ b = true) := by
      have hIc : I.card = (if (⟨v₀, hv₀⟩ : A) ∈ I then 1 else 0) + J.card := by
        rw [← hJ'_eq]
        conv_lhs => rw [hI_split]
        split_ifs with hm
        · rw [Finset.card_insert_of_notMem hv₀_not', Finset.card_map]; omega
        · simp
      by_cases hm : (⟨v₀, hv₀⟩ : A) ∈ I <;> cases b <;>
        simp only [hm, ↓reduceIte, Bool.false_eq_true, iff_false, iff_true, true_iff, false_iff,
          not_not] at hIc hIpar ⊢ <;>
        (rw [Nat.odd_iff] at hIpar ⊢; omega)
    rw [hI_split, hJ'_eq]
    dsimp only [I₀]
    by_cases hp : Odd J.card ↔ b = true
    · have hnot : (⟨v₀, hv₀⟩ : A) ∉ I := by rw [hI_card_eq]; exact not_not.mpr hp
      simp [hp, hnot, J_A]
    · have hmem : (⟨v₀, hv₀⟩ : A) ∈ I := hI_card_eq.mpr hp
      simp [hp, hmem, J_A]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨I, ⟨hpar, hsum⟩, huniq⟩ := hJ_to_I false u hu
    refine ⟨I, ⟨Nat.not_odd_iff_even.mp (by simpa using hpar), by simpa using hsum⟩,
      fun I' ⟨he, hs⟩ => huniq I' ⟨by simp [Nat.not_odd_iff_even.mpr he], by simpa using hs⟩⟩
  · obtain ⟨I, ⟨hpar, hsum⟩, huniq⟩ := hJ_to_I true u hu
    refine ⟨I, ⟨by simpa using hpar, by simpa using hsum⟩,
      fun I' ⟨ho, hs⟩ => huniq I' ⟨by simpa using ho, by simpa using hs⟩⟩

open Classical in
private theorem isPerfectCover_elem_prod_zmod_of_param {m n k : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin m → ZMod 2)) (hAcard : A.card = k + 1) (hAaff : IsAffIndep A)
    (a : A → {z : ZMod (2 ^ n) // Odd z.val})
    (V : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hUV_bot : dirSubspace A ⊓ V = ⊥) (hUV_top : dirSubspace A ⊔ V = ⊤)
    (T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ n)))
    (hTmem : ∀ x ∈ T, x.1 ∈ V ∧ Even x.2.val)
    (hTcov : ∀ g : (Fin m → ZMod 2) × ZMod (2 ^ n), g.1 ∈ V → Even g.2.val →
      coverCount (fun x : T => (x : (Fin m → ZMod 2) × ZMod (2 ^ n))) g = 1) :
    let Sodd : Finset ((Fin m → ZMod 2) × ZMod (2 ^ n)) :=
      Finset.univ.image fun v : A => (v.1, (a v).1)
    IsPerfectCover (Sodd ∪ T) ∧ ((Sodd ∪ T).filter fun x => Odd x.2.val).card = k + 1 := by
  let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
  let Sodd : Finset G := Finset.univ.image fun v : A => (v.1, (a v).1)
  change IsPerfectCover (Sodd ∪ T) ∧ ((Sodd ∪ T).filter fun x => Odd x.2.val).card = k + 1
  have hmem_Sodd (v : A) : ((v.1, (a v).1) : G) ∈ Sodd :=
    Finset.mem_image_of_mem (fun w : A => ((w.1, (a w).1) : G)) (Finset.mem_univ v)
  have hdisj : Disjoint Sodd T := by
    rw [Finset.disjoint_left]
    intro x hxO hxT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxO
    exact Nat.not_odd_iff_even.mpr (hTmem _ hxT).2 (a v).2
  have hfilt : (Sodd ∪ T).filter (fun x => Odd x.2.val) = Sodd := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxO | hxT, hodd⟩
      · exact hxO
      · exact (Nat.not_odd_iff_even.mpr (hTmem x hxT).2 hodd).elim
    · intro hxO
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxO
      exact ⟨Or.inl hxO, (a v).2⟩
  have hSodd_card : Sodd.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun u v h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_univ, Fintype.card_coe, hAcard]
  refine ⟨?_, by rw [hfilt, hSodd_card]⟩
  -- Prove IsPerfectCover (Sodd ∪ T): every g ∈ G has a unique subset sum!
  have ⟨v₀, hv₀, _⟩ := hAaff
  have hbijA := affIndep_subset_sums_bijective hAcard hAaff hv₀
  intro g
  -- Decompose g.1 into U ⊕ V (or v₀ + U ⊕ V if g.2 is odd).
  have hdecomp (w : Fin m → ZMod 2) :
      ∃! uv : (dirSubspace A) × V, uv.1.1 + uv.2.1 = w := by
    have hw : w ∈ dirSubspace A ⊔ V := hUV_top ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl, fun ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h => ?_⟩
    have hdiff : u' - u ∈ dirSubspace A ⊓ V := by
      refine ⟨(dirSubspace A).sub_mem hu' hu, ?_⟩
      have : u' - u = v - v' := by
        have h' : u' + v' = u + v := h
        exact eq_sub_of_add_eq (by
          calc (u' - u) + v' = (u' + v') - u := by abel
            _ = (u + v) - u := by rw [h']
            _ = v := by abel)
      rw [this]; exact V.sub_mem hv hv'
    rw [hUV_bot] at hdiff
    have hu_eq : u' = u := sub_eq_zero.mp hdiff
    have hv_eq : v' = v := by subst hu_eq; exact add_left_cancel h
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)
  -- Equivalence Finset (Sodd ∪ T) ≃ Finset A × Finset T.
  let eST : (A ⊕ T) ≃ (Sodd ∪ T : Finset G) :=
    Equiv.ofBijective
      (fun s => match s with
        | Sum.inl v => ⟨(v.1, (a v).1), Finset.mem_union_left _ (hmem_Sodd v)⟩
        | Sum.inr t => ⟨t.1, Finset.mem_union_right _ t.2⟩)
      ⟨fun x y h => by
        cases x with
        | inl u =>
          cases y with
          | inl v => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst (Subtype.mk.inj h)))
          | inr t =>
            exfalso
            have hv : ((u.1, (a u).1) : G) = t.1 := Subtype.mk.inj h
            exact Finset.disjoint_left.mp hdisj (hmem_Sodd u) (hv.symm ▸ t.2)
        | inr t =>
          cases y with
          | inl v =>
            exfalso
            have hv : t.1 = ((v.1, (a v).1) : G) := Subtype.mk.inj h
            exact Finset.disjoint_left.mp hdisj (hmem_Sodd v) (hv ▸ t.2)
          | inr s => exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_union.mp hx with hxO | hxT
         · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hxO
           exact ⟨Sum.inl v, Subtype.ext hv⟩
         · exact ⟨Sum.inr ⟨x, hxT⟩, Subtype.ext rfl⟩⟩
  -- Count pairs (I : Finset A, J : Finset T) summing to g.
  have hcount_eq : coverCount (fun x : (Sodd ∪ T : Finset G) => (x : G)) g =
      (Finset.univ.filter fun IJ : Finset A × Finset T =>
        (∑ v ∈ IJ.1, ((v.1, (a v).1) : G)) + (∑ t ∈ IJ.2, (t : G)) = g).card := by
    unfold coverCount
    let eSum : Finset (A ⊕ T) ≃ Finset A × Finset T :=
      { toFun := fun W =>
          (W.preimage Sum.inl (fun _ _ _ _ h => Sum.inl_injective h),
           W.preimage Sum.inr (fun _ _ _ _ h => Sum.inr_injective h))
        invFun := fun ⟨I, J⟩ =>
          I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩
        left_inv := fun W => by
          ext s; cases s <;> simp
        right_inv := fun ⟨I, J⟩ => by
          apply Prod.ext <;> (ext x; simp) }
    let eF : Finset (Sodd ∪ T : Finset G) ≃ Finset A × Finset T :=
      (Equiv.finsetCongr eST.symm).trans eSum
    refine Finset.card_bij (fun U _ => eF U) ?_ (fun _ _ _ _ h => eF.injective h) ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      rw [← hU]
      have heq_sum : (∑ v ∈ (eF U).1, ((v.1, (a v).1) : G)) + (∑ t ∈ (eF U).2, (t : G)) =
          ∑ x ∈ U, (x : G) := by
        have h1 : (∑ x ∈ U, (x : G)) = ∑ s ∈ U.map eST.symm.toEmbedding, (eST s : G) := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ => by simp
        rw [h1]
        have h2 : U.map eST.symm.toEmbedding =
            (eF U).1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              (eF U).2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext s; cases s <;> simp [eF, eSum, Equiv.finsetCongr_apply]
        rw [h2, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro s h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
          exact Sum.inl_ne_inr h2'.symm), Finset.sum_map, Finset.sum_map]
        rfl
      exact heq_sum
    · intro IJ hIJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIJ
      refine ⟨eF.symm IJ, ?_, eF.apply_symm_apply IJ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq_sum : (∑ x ∈ eF.symm IJ, (x : G)) =
          (∑ v ∈ IJ.1, ((v.1, (a v).1) : G)) + (∑ t ∈ IJ.2, (t : G)) := by
        have h1 : (∑ x ∈ eF.symm IJ, (x : G)) =
            ∑ s ∈ (eF.symm IJ).map eST.symm.toEmbedding, (eST s : G) := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ => by simp
        rw [h1]
        have h2 : (eF.symm IJ).map eST.symm.toEmbedding =
            IJ.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IJ.2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext s
          change s ∈ (Equiv.finsetCongr eST.symm) (eF.symm IJ) ↔ _
          rw [show (Equiv.finsetCongr eST.symm) (eF.symm IJ) = eSum.symm IJ by
            dsimp only [eF]; rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]]
          rfl
        rw [h2, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro s h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
          exact Sum.inl_ne_inr h2'.symm), Finset.sum_map, Finset.sum_map]
        rfl
      rw [heq_sum, hIJ]
  rw [hcount_eq]
  -- Show there is a unique (I, J) summing to g.
  have hparity_sum (I : Finset A) :
      Odd (∑ v ∈ I, (a v).1).val ↔ Odd I.card := by
    have hcast : ∀ z : ZMod (2 ^ n), Odd z.val ↔
      (ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) z) = 1 := by
      intro z
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rcases Nat.even_or_odd z.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hnot : ¬ Odd z.val := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
        conv_rhs =>
          rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        exact ⟨fun h => (hnot h).elim, fun h => (zero_ne_one h).elim⟩
      · have hodd : Odd z.val := ⟨r, hr⟩
        conv_rhs => rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
          zero_mul, zero_add, Nat.cast_one]
        exact ⟨fun _ => rfl, fun _ => hodd⟩
    rw [hcast, map_sum]
    have hall : ∑ v ∈ I, ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) (a v).1 =
        (I.card : ZMod 2) := by
      rw [Finset.sum_congr rfl fun v _ => (hcast (a v).1).mp (a v).2]
      simp
    rw [hall]
    rcases Nat.even_or_odd I.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬ Odd I.card := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      conv_lhs => rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      exact ⟨fun h => (zero_ne_one h).elim, fun h => (hnot h).elim⟩
    · have hodd : Odd I.card := ⟨r, hr⟩
      conv_lhs => rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul, zero_add, Nat.cast_one]
      exact ⟨fun _ => hodd, fun _ => rfl⟩
  have hT_even (J : Finset T) : Even (∑ t ∈ J, (t : G).2).val := by
    have hcast : ∀ z : ZMod (2 ^ n), Even z.val ↔
        ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) z = 0 := by
      intro z
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rcases Nat.even_or_odd z.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hev : Even z.val := ⟨r, hr⟩
        conv_rhs =>
          rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        exact ⟨fun _ => rfl, fun _ => hev⟩
      · have hnot : ¬ Even z.val := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
        conv_rhs => rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
          zero_mul, zero_add, Nat.cast_one]
        exact ⟨fun h => (hnot h).elim, fun h => (one_ne_zero h).elim⟩
    rw [hcast, map_sum]
    exact Finset.sum_eq_zero fun t _ => (hcast t.1.2).mp (hTmem t.1 t.2).2
  have hT_memV (J : Finset T) : (∑ t ∈ J, (t : G).1) ∈ V :=
    V.sum_mem fun t _ => (hTmem t.1 t.2).1
  have hsub_parity (z₁ z₂ : ZMod (2 ^ n)) :
      Even (z₁ - z₂).val ↔ (Odd z₁.val ↔ Odd z₂.val) := by
    have hcast : ∀ z : ZMod (2 ^ n),
        ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) z =
          if Odd z.val then 1 else 0 := by
      intro z
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rcases Nat.even_or_odd z.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hnot : ¬ Odd z.val := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
        simp only [hnot, ↓reduceIte]
        rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      · have hodd : Odd z.val := ⟨r, hr⟩
        simp only [hodd, ↓reduceIte]
        rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
          zero_add, Nat.cast_one]
    have hev : Even (z₁ - z₂).val ↔
        ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) (z₁ - z₂) = 0 := by
      rw [hcast]; split_ifs with h
      · simp [Nat.not_even_iff_odd.mpr h]
      · simp [Nat.not_odd_iff_even.mp h]
    rw [hev, map_sub, hcast, hcast]
    by_cases h1 : Odd z₁.val <;> by_cases h2 : Odd z₂.val <;> simp only [h1, h2, ↓reduceIte]
    · exact ⟨fun _ => trivial, fun _ => by decide⟩
    · exact ⟨fun h => ((show (1 : ZMod 2) - 0 ≠ 0 by decide) h).elim, fun h => (h.mp trivial).elim⟩
    · exact ⟨fun h => ((show (0 : ZMod 2) - 1 ≠ 0 by decide) h).elim, fun h => (h.mpr trivial).elim⟩
    · exact ⟨fun _ => trivial, fun _ => by decide⟩
  have huniq_IJ : ∃! IJ : Finset A × Finset T,
      (∑ v ∈ IJ.1, ((v.1, (a v).1) : G)) + (∑ t ∈ IJ.2, (t : G)) = g := by
    let w : Fin m → ZMod 2 := if Odd g.2.val then g.1 + v₀ else g.1
    obtain ⟨⟨u, v⟩, huv, huv_uniq⟩ := hdecomp w
    have hexI : ∃! I : Finset A, (Odd I.card ↔ Odd g.2.val) ∧
        (∑ x ∈ I, (x : Fin m → ZMod 2)) = (if Odd g.2.val then v₀ + u.1 else u.1) := by
      by_cases hg : Odd g.2.val
      · simp only [hg, iff_true, ↓reduceIte]; exact hbijA.2 u.1 u.2
      · simp only [hg, iff_false, ↓reduceIte]
        obtain ⟨I, ⟨he, hs⟩, hu⟩ := hbijA.1 u.1 u.2
        exact ⟨I, ⟨Nat.not_odd_iff_even.mpr he, hs⟩,
          fun I' ⟨ho, hs'⟩ => hu I' ⟨Nat.not_odd_iff_even.mp ho, hs'⟩⟩
    obtain ⟨I, ⟨hIpar, hIsum⟩, hIuniq⟩ := hexI
    have hrem_V : (g - ∑ v ∈ I, ((v.1, (a v).1) : G)).1 = v.1 := by
      have hfst : (g - ∑ v ∈ I, ((v.1, (a v).1) : G)).1 = g.1 - ∑ v ∈ I, (v : Fin m → ZMod 2) := by
        rw [Prod.fst_sub, Prod.fst_sum]
      rw [hfst, hIsum]
      have h2 (x : Fin m → ZMod 2) : x + x = 0 := by
        funext j; change x j + x j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      have hneg (x : Fin m → ZMod 2) : -x = x := by
        funext j; change -(x j) = x j; have := h2 x; have h0 : x j + x j = 0 := congrFun this j
        exact (eq_neg_of_add_eq_zero_left h0).symm
      rw [sub_eq_add_neg, hneg]
      by_cases hg : Odd g.2.val
      · simp only [hg, ↓reduceIte, w] at huv ⊢
        calc g.1 + (v₀ + u.1) = (g.1 + v₀) + u.1 := by abel
          _ = (u.1 + v.1) + u.1 := by rw [← huv]
          _ = v.1 + (u.1 + u.1) := by abel
          _ = v.1 := by rw [h2, add_zero]
      · simp only [hg, ↓reduceIte, w] at huv ⊢
        calc g.1 + u.1 = (u.1 + v.1) + u.1 := by rw [← huv]
          _ = v.1 + (u.1 + u.1) := by abel
          _ = v.1 := by rw [h2, add_zero]
    have hrem_even : Even (g - ∑ v ∈ I, ((v.1, (a v).1) : G)).2.val := by
      have hsnd : (g - ∑ v ∈ I, ((v.1, (a v).1) : G)).2 = g.2 - ∑ v ∈ I, (a v).1 := by
        rw [Prod.snd_sub, Prod.snd_sum]
      rw [hsnd, hsub_parity, hparity_sum]; exact hIpar.symm
    have hJ_card1 := hTcov (g - ∑ v ∈ I, ((v.1, (a v).1) : G)) (hrem_V ▸ v.2) hrem_even
    unfold coverCount at hJ_card1
    obtain ⟨J, hJ⟩ := Finset.card_pos.mp (by rw [hJ_card1]; exact Nat.one_pos)
    have hJ_sum : ∑ t ∈ J, (t : G) = g - ∑ v ∈ I, ((v.1, (a v).1) : G) :=
      (Finset.mem_filter.mp hJ).2
    refine ⟨(I, J), by dsimp only; rw [hJ_sum, add_sub_cancel], fun ⟨I', J'⟩ hIJ' => ?_⟩
    have hpar' : Odd I'.card ↔ Odd g.2.val := by
      have h2 : ∑ t ∈ J', (t : G).2 = g.2 - ∑ v ∈ I', (a v).1 := by
        have hs := congrArg Prod.snd hIJ'
        dsimp only at hs
        rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at hs
        exact eq_sub_of_add_eq' hs
      have hev := hT_even J'
      rw [h2, hsub_parity, hparity_sum] at hev
      exact hev.symm
    have hsum1' : (∑ x ∈ I', (x : Fin m → ZMod 2)) + (∑ t ∈ J', (t : G).1) = g.1 := by
      have hf := congrArg Prod.fst hIJ'
      dsimp only at hf
      rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum] at hf
      exact hf
    -- Show ∑_{I'} x = (if Odd g.2.val then v₀ + u else u).
    have hI'_in_U : (if Odd g.2.val then v₀ else 0) + ∑ x ∈ I', (x : Fin m → ZMod 2) ∈
        dirSubspace A := by
      have h2 (x : Fin m → ZMod 2) : x + x = 0 := by
        funext j; change x j + x j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      have hsum_shift : ∑ x ∈ I', (x.1 + v₀) =
          (∑ x ∈ I', x.1) + (if Odd I'.card then v₀ else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1; funext j; simp only [Pi.mul_apply, Pi.natCast_apply]
        rcases Nat.even_or_odd I'.card with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hnot : ¬ Odd I'.card := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
          simp only [hnot, ↓reduceIte, Pi.zero_apply]
          rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
            zero_mul]
        · have hodd : Odd I'.card := ⟨r, hr⟩
          simp only [hodd, ↓reduceIte]
          rw [hr, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
            zero_add, Nat.cast_one, one_mul]
      have hmem_dir : ∑ x ∈ I', (x.1 + v₀) ∈ dirSubspace A :=
        (dirSubspace A).sum_mem fun x _ => Submodule.subset_span ⟨x.1, x.2, v₀, hv₀, rfl⟩
      rw [hsum_shift] at hmem_dir
      have hpar_ite : (if Odd I'.card then v₀ else 0) = if Odd g.2.val then v₀ else 0 := by
        by_cases h : Odd g.2.val <;> simp [h, hpar']
      rw [hpar_ite, add_comm] at hmem_dir
      exact hmem_dir
    have huv_eq' : (⟨(if Odd g.2.val then v₀ else 0) + ∑ x ∈ I', (x : Fin m → ZMod 2), hI'_in_U⟩,
        ⟨∑ t ∈ J', (t : G).1, hT_memV J'⟩) = (u, v) := by
      apply huv_uniq
      change ((if Odd g.2.val then v₀ else 0) + ∑ x ∈ I', x.1) + ∑ t ∈ J', (t : G).1 = w
      rw [add_assoc, hsum1']
      by_cases hg : Odd g.2.val <;> simp [hg, w, add_comm]
    have hI'_sum_eq : ∑ x ∈ I', (x : Fin m → ZMod 2) = if Odd g.2.val then v₀ + u.1 else u.1 := by
      have h1 : (if Odd g.2.val then v₀ else 0) + ∑ x ∈ I', (x : Fin m → ZMod 2) = u.1 :=
        congrArg (fun p : dirSubspace A × V => p.1.1) huv_eq'
      have h2 (x : Fin m → ZMod 2) : x + x = 0 := by
        funext j; change x j + x j = 0; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      by_cases hg : Odd g.2.val
      · simp only [hg, ↓reduceIte] at h1 ⊢
        calc ∑ x ∈ I', x.1 = (v₀ + v₀) + ∑ x ∈ I', x.1 := by rw [h2, zero_add]
          _ = v₀ + (v₀ + ∑ x ∈ I', x.1) := by abel
          _ = v₀ + u.1 := by rw [h1]
      · simpa [hg] using h1
    have hI'_eq : I' = I := hIuniq I' ⟨hpar', hI'_sum_eq⟩
    rw [hI'_eq] at hIJ'
    have hJ'_sum : ∑ t ∈ J', (t : G) = g - ∑ v ∈ I, ((v.1, (a v).1) : G) :=
      eq_sub_of_add_eq' hIJ'
    have hJ'_eq : J' = J :=
      (Finset.card_le_one_iff.mp hJ_card1.le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'_sum⟩) hJ
    exact Prod.ext hI'_eq hJ'_eq
  obtain ⟨IJ, hIJ, hIJuniq⟩ := huniq_IJ
  have hfilt : (Finset.univ.filter fun p : Finset A × Finset T =>
      (∑ v ∈ p.1, ((v.1, (a v).1) : G)) + (∑ t ∈ p.2, (t : G)) = g) = {IJ} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hIJuniq p, fun h => h ▸ hIJ⟩
  rw [hfilt, Finset.card_singleton]

open Classical in
private theorem perfectCover_elem_prod_zmod_to_param {m n k : ℕ} (hn : 1 ≤ n) (hkm : k ≤ m) :
    ∀ S : {S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ n)) //
      IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = k + 1},
    let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
    let Sodd := S.1.filter fun x => Odd x.2.val
    let Seven := S.1.filter fun x => ¬ Odd x.2.val
    let A := Sodd.image Prod.fst
    let V := Submodule.span (ZMod 2) {v | ∃ x ∈ Seven, v = x.1}
    A.card = k + 1 ∧ IsAffIndep A ∧ Set.InjOn Prod.fst (Sodd : Set G) ∧
      dirSubspace A ⊓ V = ⊥ ∧ dirSubspace A ⊔ V = ⊤ ∧
      (∀ g : G, g.1 ∈ V → Even g.2.val → coverCount (fun x : Seven => (x : G)) g = 1) := by
  let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
  have hG_card : Fintype.card G = 2 ^ (m + n) := by
    rw [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, ← pow_add]
  rintro ⟨S, hS, hodd_card⟩
  have hScard : S.card = m + n := card_of_isPerfectCover hG_card hS
  let Sodd := S.filter fun x => Odd x.2.val
  let Seven := S.filter fun x => ¬ Odd x.2.val
  have hdisj : Disjoint Sodd Seven := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Sodd ∪ Seven = S := Finset.filter_union_filter_not_eq _ _
  have heven_card : Seven.card = m + n - (k + 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, hodd_card] at this; omega
  -- Index S by Fin (m + n) with Sodd in indices < k + 1 and Seven in indices ≥ k + 1.
  let eOdd : Fin (k + 1) ≃ Sodd :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hodd_card])).symm
  let eEven : Fin (m + n - (k + 1)) ≃ Seven :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heven_card])).symm
  let s : Fin (m + n) → G := fun i =>
    if hi : i.val < k + 1 then (eOdd ⟨i.val, hi⟩).1
    else (eEven ⟨i.val - (k + 1), by omega⟩).1
  have hs_bij : Function.Bijective (fun i : Fin (m + n) => (⟨s i, by
      dsimp only [s]; split_ifs with hi
      · exact (Finset.mem_filter.mp (eOdd ⟨i.val, hi⟩).2).1
      · exact (Finset.mem_filter.mp (eEven ⟨i.val - (k + 1), by omega⟩).2).1⟩ : S)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => ?_, by
      rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩
    have hval := congrArg Subtype.val hij
    dsimp only [s] at hval
    by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
    · simp only [hi, hj, ↓reduceDIte] at hval
      have := eOdd.injective (Subtype.ext hval)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact (Finset.disjoint_left.mp hdisj (eOdd ⟨i.val, hi⟩).2 (hval ▸ (eEven _).2)).elim
    · simp only [hi, hj, ↓reduceDIte] at hval
      exact (Finset.disjoint_left.mp hdisj (hval.symm ▸ (eOdd ⟨j.val, hj⟩).2) (eEven _).2).elim
    · simp only [hi, hj, ↓reduceDIte] at hval
      have := eEven.injective (Subtype.ext hval)
      have hsub : i.val - (k + 1) = j.val - (k + 1) := by simpa using congrArg Fin.val this
      exact Fin.ext (by omega)
  have hs_cov : IsPerfectMCover 1 s := fun g => by
    rw [← hS g, ← coverCount_reindex (Equiv.ofBijective _ hs_bij)]; rfl
  have hs_odd : ∀ i : Fin (m + n), Odd (s i).2.val ↔ i.val < k + 1 := by
    intro i
    dsimp only [s]
    split_ifs with hi
    · exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp (eOdd ⟨i.val, hi⟩).2).2⟩
    · exact ⟨fun h => ((Finset.mem_filter.mp (eEven _).2).2 h).elim, fun h => (hi h).elim⟩
  have hspan := perfectCover_odd_even_span (m := m) (n := n) (k := k) (by omega) hs_cov hs_odd
  have htail := perfectCover_even_tail_coverCount (m := m) (n := n) (k := k)
    (by omega) hs_cov hs_odd
  -- Identify U_span and V_span with dirSubspace A and V.
  let v₀ : Fin m → ZMod 2 := (s ⟨0, by omega⟩).1
  have hSodd_eq : Sodd = Finset.univ.image (fun i : Fin (k + 1) => s ⟨i.val, by omega⟩) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨eOdd.symm ⟨x, hx⟩, ?_⟩
      simp only [s, (eOdd.symm ⟨x, hx⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      simp only [s, i.isLt, ↓reduceDIte, Fin.eta]
      exact (eOdd i).2
  have hSeven_eq : Seven =
    Finset.univ.image (fun i : {i : Fin (m + n) // k + 1 ≤ i.val} => s i.1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · intro hx
      let j := eEven.symm ⟨x, hx⟩
      have hj := j.isLt
      refine ⟨⟨k + 1 + j.val, by omega⟩, by dsimp only; omega, ?_⟩
      simp only [s, show ¬ (k + 1 + j.val < k + 1) by omega, ↓reduceDIte]
      have hsub : k + 1 + j.val - (k + 1) = j.val := Nat.add_sub_cancel_left (k + 1) j.val
      have hfin : (⟨k + 1 + j.val - (k + 1), by omega⟩ : Fin (m + n - (k + 1))) = j :=
        Fin.ext hsub
      rw [hfin]
      exact congrArg Subtype.val (eEven.apply_symm_apply ⟨x, hx⟩)
    · rintro ⟨i, hi, rfl⟩
      simp only [s, show ¬ (i.val < k + 1) by omega, ↓reduceDIte]
      exact (eEven _).2
  have hU_eq : Submodule.span (ZMod 2)
      {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < k + 1 ∧ v = (s ⟨0, by omega⟩).1 + (s i).1} =
      dirSubspace (Sodd.image Prod.fst) := by
    have hv₀_mem : v₀ ∈ Sodd.image Prod.fst :=
      Finset.mem_image_of_mem Prod.fst (hSodd_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    rw [dirSubspace_eq_span_base hv₀_mem]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_image, hSodd_eq]
    constructor
    · rintro ⟨i, hi1, hik, rfl⟩
      refine ⟨(s i).1, ⟨?_, ⟨s i,
        ⟨(⟨i.val, hik⟩ : Fin (k + 1)), Finset.mem_univ _,
          congrArg s (Fin.ext rfl)⟩, rfl⟩⟩,
        add_comm _ _⟩
      -- If (s i).1 = v₀, then finrank U < k, contradiction!
      intro heq
      have hlt : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            {v | ∃ j : Fin (m + n), 1 ≤ j.val ∧ j.val < k + 1 ∧
              v = (s ⟨0, by omega⟩).1 + (s j).1}) < k := by
        let f : Fin k → (Fin m → ZMod 2) := fun j =>
          (s ⟨0, by omega⟩).1 + (s ⟨j.val + 1, by omega⟩).1
        have hset_eq : {v | ∃ j : Fin (m + n), 1 ≤ j.val ∧ j.val < k + 1 ∧
            v = (s ⟨0, by omega⟩).1 + (s j).1} = Set.range f := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_range, f]
          refine ⟨fun ⟨j, hj1, hjk, hw⟩ => ⟨⟨j.val - 1, by omega⟩, ?_⟩,
            fun ⟨j, hw⟩ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩, by dsimp only; omega,
              by have := j.isLt; dsimp only; omega, hw.symm⟩⟩
          have hj := j.isLt
          have hsi : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + n)) = j := Fin.ext (by dsimp only; omega)
          exact (congrArg (fun x => (s ⟨0, by omega⟩).1 + (s x).1) hsi).trans hw.symm
        rw [hset_eq]
        have hzero : f ⟨i.val - 1, by omega⟩ = 0 := by
          dsimp only [f]
          have hi := i.isLt
          have hsi : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + n)) = i := Fin.ext (by dsimp only; omega)
          rw [hsi, heq]
          funext t; change v₀ t + v₀ t = 0; rw [← two_mul, show (2 : ZMod 2) =
            0 by decide, zero_mul]
        have hsub : Set.range f ⊆ insert 0 (Set.range fun j : {j : Fin k // j ≠ ⟨i.val - 1,
          by omega⟩} => f j.1) := by
          rintro _ ⟨j, rfl⟩
          by_cases hj : j = ⟨i.val - 1, by omega⟩
          · rw [hj, hzero]; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩
        have hle1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) ≤
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
              (Set.range fun j : {j : Fin k // j ≠ ⟨i.val - 1, by omega⟩} => f j.1)) := by
          apply Submodule.finrank_mono
          rw [Submodule.span_le]
          rintro w hw
          rcases hsub hw with rfl | hw'
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span hw'
        have hle2 := finrank_span_le_card (R := ZMod 2)
          (Set.range fun j : {j : Fin k // j ≠ ⟨i.val - 1, by omega⟩} => f j.1)
        have hcard_lt : Fintype.card {j : Fin k // j ≠ ⟨i.val - 1, by omega⟩} = k - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hle3 : (Set.range fun j : {j : Fin k // j ≠ ⟨i.val - 1,
          by omega⟩} => f j.1).toFinset.card ≤
            k - 1 := by
          rw [← hcard_lt]
          exact (Set.toFinset_range
            (fun j : {j : Fin k // j ≠ ⟨i.val - 1, by omega⟩} => f j.1)).symm ▸
              Finset.card_image_le
        have hle4 := hle1.trans (hle2.trans (by simpa using hle3))
        omega
      omega
    · rintro ⟨w, ⟨hwne, ⟨_, ⟨j, _, rfl⟩, rfl⟩⟩, rfl⟩
      have hj := j.isLt
      have hj1 : 1 ≤ j.val := by
        by_contra h0
        have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
        exact hwne (by rw [hj0]; rfl)
      exact ⟨⟨j.val, by omega⟩, hj1, hj, add_comm _ _⟩
  have hV_eq : Submodule.span (ZMod 2) {v | ∃ i : Fin (m + n), k + 1 ≤ i.val ∧ v = (s i).1} =
      Submodule.span (ZMod 2) {v | ∃ x ∈ Seven, v = x.1} := by
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, hSeven_eq, Finset.mem_image, Finset.mem_univ, true_and,
      Subtype.exists]
    exact ⟨fun ⟨i, hi, hv⟩ => ⟨s i, ⟨i, hi, rfl⟩, hv⟩,
      fun ⟨_, ⟨i, hi, rfl⟩, hv⟩ => ⟨i, hi, hv⟩⟩
  -- From finrank U = k and U spanned by k vectors {(s 0).1 + (s j).1 | 1 ≤ j ≤ k}, those k vectors
  -- are linearly independent, so (s i).1 are all distinct!
  let uVec : Fin k → (Fin m → ZMod 2) := fun j => (s ⟨0, by omega⟩).1 + (s ⟨j.val + 1, by omega⟩).1
  have huVec_span : Submodule.span (ZMod 2) (Set.range uVec) =
      Submodule.span (ZMod 2)
        {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < k + 1 ∧ v = (s ⟨0, by omega⟩).1 + (s i).1} := by
    congr 1; ext w; simp only [Set.mem_range, Set.mem_ofPred_eq, uVec]
    constructor
    · rintro ⟨j, hw⟩
      have hj := j.isLt
      exact ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, hw.symm⟩
    · rintro ⟨i, hi1, hik, hw⟩
      have hi := i.isLt
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      rw [hw]
      have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + n)) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
  have huVec_li : LinearIndependent (ZMod 2) uVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    by_contra hne
    have hcj₀ : c j₀ = 1 := by
      have := (c j₀).val_lt
      have hval : (c j₀).val ≠ 0 := fun h0 => hne (by rw [← ZMod.natCast_zmod_val (c j₀), h0,
        Nat.cast_zero])
      rw [← ZMod.natCast_zmod_val (c j₀), show (c j₀).val = 1 by omega, Nat.cast_one]
    have h2x (x : Fin m → ZMod 2) : x + x = 0 := by
      funext t; change x t + x t = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have hu0_mem : uVec j₀ ∈ Submodule.span (ZMod 2)
        (Set.range fun j : {j : Fin k // j ≠ j₀} => uVec j.1) := by
      have hsum : uVec j₀ + ∑ j ∈ Finset.univ.erase j₀, c j • uVec j = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun j => c j • uVec j) (Finset.mem_univ j₀)
        rw [hcj₀, one_smul] at this
        rw [this, hc]
      have hu0_eq : uVec j₀ = ∑ j ∈ Finset.univ.erase j₀, c j • uVec j := by
        calc uVec j₀ = uVec j₀ + (uVec j₀ + ∑ j ∈ Finset.univ.erase j₀, c j • uVec j) := by
              rw [hsum, add_zero]
          _ = (uVec j₀ + uVec j₀) + ∑ j ∈ Finset.univ.erase j₀, c j • uVec j := by abel
          _ = ∑ j ∈ Finset.univ.erase j₀, c j • uVec j := by rw [h2x, zero_add]
      rw [hu0_eq]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩
    have hle_span : Submodule.span (ZMod 2) (Set.range uVec) ≤
        Submodule.span (ZMod 2) (Set.range fun j : {j : Fin k // j ≠ j₀} => uVec j.1) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₀
      · subst hj; exact hu0_mem
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have hle1 := Submodule.finrank_mono hle_span
    have hle2 := finrank_span_le_card (R := ZMod 2)
      (Set.range fun j : {j : Fin k // j ≠ j₀} => uVec j.1)
    have hcard_lt : Fintype.card {j : Fin k // j ≠ j₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hle3 : (Set.range fun j : {j : Fin k // j ≠ j₀} => uVec j.1).toFinset.card ≤ k - 1 := by
      rw [← hcard_lt]
      exact (Set.toFinset_range (fun j : {j : Fin k // j ≠ j₀} => uVec j.1)).symm ▸
        Finset.card_image_le
    have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range uVec)) = k := by
      rw [huVec_span]; exact hspan.1
    have hkpos : 0 < k := Fin.pos j₀
    have hle4 := hle1.trans (hle2.trans (by simpa using hle3))
    omega
  have hfst_inj : Set.InjOn Prod.fst (Sodd : Set G) := by
    intro x hx y hy hxy
    rw [hSodd_eq] at hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i = j := by
      revert hxy
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hxy
      · rfl
      · exfalso
        simp only [Fin.val_zero, Fin.val_succ] at hxy
        have h0 : uVec j' = 0 := by
          dsimp only [uVec]; rw [← hxy]
          funext t; change (s ⟨0, by omega⟩).1 t + (s ⟨0, by omega⟩).1 t = 0
          rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        exact huVec_li.ne_zero j' h0
      · exfalso
        simp only [Fin.val_zero, Fin.val_succ] at hxy
        have h0 : uVec i' = 0 := by
          dsimp only [uVec]; rw [hxy]
          funext t; change (s ⟨0, by omega⟩).1 t + (s ⟨0, by omega⟩).1 t = 0
          rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
        exact huVec_li.ne_zero i' h0
      · simp only [Fin.val_succ] at hxy
        have h1 : uVec i' = uVec j' := by
          dsimp only [uVec]; exact congrArg ((s ⟨0, by omega⟩).1 + ·) hxy
        exact congrArg Fin.succ (huVec_li.injective h1)
    rw [hij]
  have hA_card : (Sodd.image Prod.fst).card = k + 1 := by
    rw [Finset.card_image_of_injOn hfst_inj, hodd_card]
  have hA_aff : IsAffIndep (Sodd.image Prod.fst) := by
    have hv₀_mem : v₀ ∈ Sodd.image Prod.fst :=
      Finset.mem_image_of_mem Prod.fst (hSodd_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    refine ⟨v₀, hv₀_mem, ?_⟩
    let eA : ((Sodd.image Prod.fst).erase v₀) ≃ Fin k :=
      (Equiv.ofBijective (fun j : Fin k => (⟨(s ⟨j.val + 1, by omega⟩).1, Finset.mem_erase.mpr
          ⟨fun h => huVec_li.ne_zero j (by
              dsimp only [uVec]; rw [h]
              funext t; change v₀ t + v₀ t = 0
              rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]),
            Finset.mem_image_of_mem Prod.fst
              (hSodd_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨j.val +
                1, by omega⟩ : Fin (k + 1))))⟩⟩ :
          (Sodd.image Prod.fst).erase v₀))
        ⟨fun i j h => huVec_li.injective (by
            dsimp only [uVec]; exact congrArg (v₀ + ·) (Subtype.mk.inj h)),
         fun ⟨w, hw⟩ => by
           obtain ⟨hwne, hwA⟩ := Finset.mem_erase.mp hw
           obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwA
           rw [hSodd_eq] at hx
           obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
           by_cases hi0 : i = 0
           · subst hi0; exact (hwne rfl).elim
           · have hival : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
             have hi := i.isLt
             refine ⟨⟨i.val - 1, by omega⟩, Subtype.ext ?_⟩
             change (s ⟨i.val - 1 + 1, by omega⟩).1 = (s ⟨i.val, by omega⟩).1
             exact congrArg Prod.fst (congrArg s (Fin.ext (by dsimp only; omega)))⟩).symm
    have hcomp : (fun x : (Sodd.image Prod.fst).erase v₀ => x.1 + v₀) = uVec ∘ eA := by
      funext x
      have h1 := congrArg Subtype.val (eA.symm_apply_apply x)
      simp only [Function.comp_apply, uVec]
      rw [← h1, add_comm]; rfl
    rw [hcomp]
    exact huVec_li.comp eA eA.injective
  refine ⟨hA_card, hA_aff, hfst_inj, ?_, ?_, fun g hgV hge => ?_⟩
  · rw [← hU_eq, ← hV_eq]; exact hspan.2.2.1
  · rw [← hU_eq, ← hV_eq]; exact hspan.2.2.2
  · have hcov := htail g (hV_eq.symm ▸ hgV) hge
    let eEv : {i : Fin (m + n) // k + 1 ≤ i.val} ≃ Seven :=
      Equiv.ofBijective (fun i => ⟨s i.1,
        hSeven_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h => Subtype.ext (hs_bij.1 (Subtype.ext (Subtype.mk.inj h))),
         fun ⟨x, hx⟩ => by
           rw [hSeven_eq] at hx
           obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
           exact ⟨i, rfl⟩⟩
    have hre := coverCount_reindex eEv (fun x : Seven => (x : G)) g
    exact hre.symm.trans hcov

private theorem card_subspace_even_covers {m n k : ℕ} (hn : 1 ≤ n)
    (V : Submodule (ZMod 2) (Fin m → ZMod 2)) (hV : Module.finrank (ZMod 2) V = m - k) :
    Nat.card {T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ n)) //
      (∀ x ∈ T, x.1 ∈ V ∧ Even x.2.val) ∧
      (∀ g : (Fin m → ZMod 2) × ZMod (2 ^ n), g.1 ∈ V → Even g.2.val →
        coverCount (fun x : T => (x : (Fin m → ZMod 2) × ZMod (2 ^ n))) g = 1)} =
      count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
  -- Even subgroup of ZMod (2^n) is isomorphic to ZMod (2^(n-1)) via doubling.
  let doubleMap : ZMod (2 ^ (n - 1)) →+ ZMod (2 ^ n) :=
    { toFun := fun y => ((2 * y.val : ℕ) : ZMod (2 ^ n))
      map_zero' := by simp
      map_add' := fun y₁ y₂ => by
        rw [ZMod.val_add]
        have hdvd : 2 ^ n ∣ 2 * (2 ^ (n - 1) * ((y₁.val + y₂.val) / 2 ^ (n - 1))) := by
          rw [← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
          exact dvd_mul_right _ _
        have hmod : 2 * ((y₁.val + y₂.val) % 2 ^ (n - 1)) +
            2 * (2 ^ (n - 1) * ((y₁.val + y₂.val) / 2 ^ (n - 1))) =
            2 * y₁.val + 2 * y₂.val := by
          rw [← mul_add, Nat.mod_add_div, mul_add]
        have hcast := congrArg (Nat.cast (R := ZMod (2 ^ n))) hmod
        simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero] at hcast
        exact hcast }
  have hdouble_inj : Function.Injective doubleMap := by
    intro y₁ y₂ h
    have hlt1 : 2 * y₁.val < 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
      have := y₁.val_lt; omega
    have hlt2 : 2 * y₂.val < 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
      have := y₂.val_lt; omega
    have hval := congrArg ZMod.val h
    simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have : y₁.val = y₂.val := by omega
    rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, this]
  have hdouble_range (z : ZMod (2 ^ n)) : Even z.val ↔
    ∃ y : ZMod (2 ^ (n - 1)), doubleMap y = z := by
    constructor
    · rintro ⟨r, hr⟩
      have hrlt : r < 2 ^ (n - 1) := by
        have := z.val_lt
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
        omega
      refine ⟨(r : ZMod (2 ^ (n - 1))), ?_⟩
      simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast_of_lt hrlt]
      rw [← ZMod.natCast_zmod_val z, hr, two_mul]
    · rintro ⟨y, rfl⟩
      have hlt : 2 * y.val < 2 ^ n := by
        have := y.val_lt
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
        omega
      simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast_of_lt hlt]
      exact ⟨y.val, by ring⟩
  let eV : V ≃ₗ[ZMod 2] (Fin (m - k) → ZMod 2) :=
    LinearEquiv.ofFinrankEq V (Fin (m - k) →
      ZMod 2) (by rw [hV, Module.finrank_pi, Fintype.card_fin])
  let K := (Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))
  -- Build emb directly as (v, y) ↦ ((eV.symm v).1, doubleMap y).
  let emb : K →+ G :=
    { toFun := fun p => ((eV.symm p.1).1, doubleMap p.2)
      map_zero' := Prod.ext (by simp) (map_zero doubleMap)
      map_add' := fun p q =>
        Prod.ext (by change (eV.symm (p.1 + q.1)).1 = (eV.symm p.1).1 + (eV.symm q.1).1
                     rw [map_add]; rfl) (map_add doubleMap _ _) }
  have hemb_inj : Function.Injective emb := fun p q h =>
    Prod.ext (eV.symm.injective (Subtype.ext (congrArg Prod.fst h)))
      (hdouble_inj (congrArg Prod.snd h))
  have hemb_mem (g : G) : (g.1 ∈ V ∧ Even g.2.val) ↔ ∃ p : K, emb p = g := by
    constructor
    · rintro ⟨hgV, hge⟩
      obtain ⟨y, hy⟩ := (hdouble_range g.2).mp hge
      exact ⟨(eV ⟨g.1, hgV⟩, y), Prod.ext (by simp [emb]) hy⟩
    · rintro ⟨⟨v, y⟩, rfl⟩
      exact ⟨(eV.symm v).2, (hdouble_range _).mpr ⟨y, rfl⟩⟩
  rw [count, Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨T, hTmem, hTcov⟩ =>
        ⟨Finset.univ.filter fun p : K => emb p ∈ T, fun p => by
          let eT : {p : K // emb p ∈ T} ≃ T :=
            Equiv.ofBijective (fun q => ⟨emb q.1, q.2⟩)
              ⟨fun q₁ q₂ h => Subtype.ext (hemb_inj (congrArg Subtype.val h)),
               fun ⟨x, hx⟩ => by
                 obtain ⟨p, hp⟩ := (hemb_mem x).mp (hTmem x hx)
                 exact ⟨⟨p, hp.symm ▸ hx⟩, Subtype.ext hp⟩⟩
          have hcov := hTcov (emb p) (hemb_mem (emb p) |>.mpr ⟨p, rfl⟩).1
            (hemb_mem (emb p) |>.mpr ⟨p, rfl⟩).2
          have hre := coverCount_reindex eT (fun x : T => (x : G)) (emb p)
          refine (?_ : coverCount
            (fun x : (Finset.univ.filter fun p : K => emb p ∈ T) => (x : K)) p =
              coverCount ((fun x : T => (x : G)) ∘ eT) (emb p)).trans (hre.trans hcov)
          unfold coverCount
          refine Finset.card_bij (fun I _ => I.map ⟨fun q => ⟨q.1,
              (Finset.mem_filter.mp (show q.1 ∈ Finset.univ.filter fun p : K => emb p ∈ T from
                q.2)).2⟩,
              fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := fun p : K => emb p ∈ T))
                h)⟩) ?_ ?_ ?_
          · intro I hI
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
            rw [Finset.sum_map]
            change ∑ q ∈ I, emb q.1 = emb p
            rw [← map_sum, hI]
          · intro I₁ _ I₂ _ h; exact Finset.map_injective _ h
          · intro J hJ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
            refine ⟨J.map ⟨fun q => ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩,
                fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_map]
              apply hemb_inj; rw [map_sum]; exact hJ
            · ext ⟨x, hx⟩
              simp only [Finset.mem_map]
              exact ⟨fun ⟨_, ⟨w, hmem, heq1⟩, heq2⟩ =>
                  (Subtype.ext ((congrArg Subtype.val heq1).trans (congrArg Subtype.val heq2)) :
                    w = ⟨x, hx⟩) ▸ hmem,
                fun hmem => ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
                  ⟨⟨x, hx⟩, hmem, rfl⟩, rfl⟩⟩⟩
      invFun := fun ⟨U, hU⟩ =>
        ⟨U.image emb,
         fun x hx => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact (hemb_mem _).mpr ⟨p,
           rfl⟩,
         fun g hgV hge => by
           obtain ⟨p, rfl⟩ := (hemb_mem g).mp ⟨hgV, hge⟩
           let eU : U ≃ (U.image emb : Finset G) :=
             Equiv.ofBijective (fun q => ⟨emb q.1, Finset.mem_image_of_mem emb q.2⟩)
               ⟨fun q₁ q₂ h => Subtype.ext (hemb_inj (Subtype.mk.inj h)),
                fun ⟨x, hx⟩ => by
                  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
                  exact ⟨⟨q, hq⟩, rfl⟩⟩
           have hre := coverCount_reindex eU (fun x : (U.image emb : Finset G) => (x : G)) (emb p)
           refine hre.symm.trans ((?_ : coverCount ((fun x : (U.image emb : Finset G) => (x :
             G)) ∘ eU) (emb p) =
               coverCount (fun x : U => (x : K)) p).trans (hU p))
           unfold coverCount
           congr 1
           apply Finset.filter_congr
           intro I _
           change (∑ q ∈ I, emb q.1) = emb p ↔ (∑ q ∈ I, q.1) = p
           rw [← map_sum, hemb_inj.eq_iff]⟩
      left_inv := fun ⟨T, hTmem, _⟩ => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ hp, fun hx => by
          obtain ⟨p, hp⟩ := (hemb_mem x).mp (hTmem x hx)
          exact ⟨p, hp.symm ▸ hx, hp⟩⟩
      right_inv := fun ⟨U, _⟩ => by
        apply Subtype.ext; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨q, hq, hqp⟩ => hemb_inj hqp ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩ }

open Classical in
/-- Counting perfect covers of `(Fin m → ZMod 2) × ZMod (2 ^ n)` with exactly `k + 1` odd second
coordinates (`0 ≤ k ≤ m`, `n ≥ 1`). -/
private theorem card_elem_prod_zmod_filter_odd {m n k : ℕ} (hn : 1 ≤ n) (hkm : k ≤ m) :
    (Nat.card {S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ n)) //
        IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = k + 1} : ℚ) =
      ((2 : ℚ) ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
        2 ^ (k * (m - k)) * 2 ^ ((k + 1) * (n - 1)) *
        count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))) := by
  let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
  have hG_card : Fintype.card G = 2 ^ (m + n) := by
    rw [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, ← pow_add]
  -- Even subgroup of ZMod (2^n) is isomorphic to ZMod (2^(n-1)) via doubling.
  let doubleMap : ZMod (2 ^ (n - 1)) →+ ZMod (2 ^ n) :=
    { toFun := fun y => ((2 * y.val : ℕ) : ZMod (2 ^ n))
      map_zero' := by simp
      map_add' := fun y₁ y₂ => by
        rw [ZMod.val_add]
        have hdvd : 2 ^ n ∣ 2 * (2 ^ (n - 1) * ((y₁.val + y₂.val) / 2 ^ (n - 1))) := by
          rw [← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
          exact dvd_mul_right _ _
        have hmod : 2 * ((y₁.val + y₂.val) % 2 ^ (n - 1)) +
            2 * (2 ^ (n - 1) * ((y₁.val + y₂.val) / 2 ^ (n - 1))) =
            2 * y₁.val + 2 * y₂.val := by
          rw [← mul_add, Nat.mod_add_div, mul_add]
        have hcast := congrArg (Nat.cast (R := ZMod (2 ^ n))) hmod
        simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero] at hcast
        exact hcast }
  have hdouble_inj : Function.Injective doubleMap := by
    intro y₁ y₂ h
    have hlt1 : 2 * y₁.val < 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
      have := y₁.val_lt; omega
    have hlt2 : 2 * y₂.val < 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
      have := y₂.val_lt; omega
    have hval := congrArg ZMod.val h
    simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have : y₁.val = y₂.val := by omega
    rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, this]
  have hdouble_range (z : ZMod (2 ^ n)) : Even z.val ↔
    ∃ y : ZMod (2 ^ (n - 1)), doubleMap y = z := by
    constructor
    · rintro ⟨r, hr⟩
      have hrlt : r < 2 ^ (n - 1) := by
        have := z.val_lt
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
        omega
      refine ⟨(r : ZMod (2 ^ (n - 1))), ?_⟩
      simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast_of_lt hrlt]
      rw [← ZMod.natCast_zmod_val z, hr, two_mul]
    · rintro ⟨y, rfl⟩
      have hlt : 2 * y.val < 2 ^ n := by
        have := y.val_lt
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
        omega
      simp only [doubleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast_of_lt hlt]
      exact ⟨y.val, by ring⟩
  have hcount_V (V : Submodule (ZMod 2) (Fin m → ZMod 2))
      (hV : Module.finrank (ZMod 2) V = m - k) :=
    card_subspace_even_covers (m := m) (n := n) (k := k) hn V hV
  -- Now parameterize valid perfect covers S with |S_odd| = k + 1 by:
  -- 1. A : Finset (Fin m → ZMod 2) of size k + 1, affinely independent (first coords of S_odd)
  -- 2. a : A → {z : ZMod (2^n) // Odd z.val} (odd second coords of S_odd)
  -- 3. V : complement of dirSubspace A in (Fin m → ZMod 2)
  -- 4. T : even tail covering V × Even(ZMod (2^n)).
  let OddZ := {z : ZMod (2 ^ n) // Odd z.val}
  have hOddZ_card : Fintype.card OddZ = 2 ^ (n - 1) := by
    have htot : Fintype.card (ZMod (2 ^ n)) = 2 ^ n := ZMod.card _
    have heven : Fintype.card {z : ZMod (2 ^ n) // Even z.val} = 2 ^ (n - 1) := by
      refine (Fintype.card_congr
        (Equiv.ofBijective (fun y : ZMod (2 ^ (n - 1)) =>
            (⟨doubleMap y, (hdouble_range _).mpr ⟨y, rfl⟩⟩ : {z : ZMod (2 ^ n) // Even z.val}))
          ⟨fun y₁ y₂ h => hdouble_inj (congrArg Subtype.val h),
           fun ⟨z, hz⟩ => by obtain ⟨y, rfl⟩ := (hdouble_range z).mp hz; exact ⟨y,
             rfl⟩⟩)).symm.trans
        (ZMod.card _)
    have hcompl : Fintype.card OddZ = Fintype.card {z : ZMod (2 ^ n) // ¬ Even z.val} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun z => Nat.not_even_iff_odd.symm)
    rw [hcompl, Fintype.card_subtype_compl, htot, heven]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', show n - 1 + 1 = n by omega]
    omega
  let Param :=
    Σ A : {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A},
      (A.1 → OddZ) ×
      (Σ V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) //
          dirSubspace A.1 ⊓ V = ⊥ ∧ dirSubspace A.1 ⊔ V = ⊤},
        {T : Finset G //
          (∀ x ∈ T, x.1 ∈ V.1 ∧ Even x.2.val) ∧
          (∀ g : G, g.1 ∈ V.1 → Even g.2.val → coverCount (fun x : T => (x : G)) g = 1)})
  have hfwd := perfectCover_elem_prod_zmod_to_param (m := m) (n := n) (k := k) hn hkm
  have hbwd : ∀ p : Param,
      IsPerfectCover ((Finset.univ.image fun v : p.1.1 => (v.1, (p.2.1 v).1)) ∪ p.2.2.2.1) ∧
        (((Finset.univ.image fun v : p.1.1 => (v.1, (p.2.1 v).1)) ∪ p.2.2.2.1).filter
          fun x => Odd x.2.val).card = k + 1 :=
    fun p => isPerfectCover_elem_prod_zmod_of_param hn p.1.1 p.1.2.1 p.1.2.2 p.2.1
      p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  -- Bijection from Param to {S // IsPerfectCover S ∧ |S_odd| = k + 1}.
  let fromParam : Param →
      {S : Finset G // IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = k + 1} := fun p =>
    ⟨(Finset.univ.image fun v : p.1.1 => (v.1, (p.2.1 v).1)) ∪ p.2.2.2.1, hbwd p⟩
  have hfrom_inj : Function.Injective fromParam := by
    rintro ⟨⟨A₁, hA1c, hA1a⟩, a₁, ⟨V₁, hV1b, hV1t⟩, ⟨T₁, hT1m, hT1c⟩⟩
           ⟨⟨A₂, hA2c, hA2a⟩, a₂, ⟨V₂, hV2b, hV2t⟩, ⟨T₂, hT2m, hT2c⟩⟩ heq
    have hSet : ((Finset.univ.image fun v : A₁ => ((v.1, (a₁ v).1) : G)) ∪ T₁) =
        ((Finset.univ.image fun v : A₂ => ((v.1, (a₂ v).1) : G)) ∪ T₂) :=
      congrArg Subtype.val heq
    have hfilt_odd (A : Finset (Fin m → ZMod 2)) (a : A → OddZ) (T : Finset G)
        (hTe : ∀ x ∈ T, Even x.2.val) :
        ((Finset.univ.image fun v : A => ((v.1, (a v).1) : G)) ∪ T).filter (fun x => Odd x.2.val) =
          Finset.univ.image fun v : A => ((v.1, (a v).1) : G) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, ho⟩
        · exact hx
        · exact (Nat.not_odd_iff_even.mpr (hTe x hx) ho).elim
      · intro hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨Or.inl hx, (a v).2⟩
    have hfilt_even (A : Finset (Fin m → ZMod 2)) (a : A → OddZ) (T : Finset G)
        (hTe : ∀ x ∈ T, Even x.2.val) :
        ((Finset.univ.image fun v : A => ((v.1, (a v).1) : G)) ∪
          T).filter (fun x => ¬ Odd x.2.val) =
          T := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hno⟩
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact (hno (a v).2).elim
        · exact hx
      · intro hx; exact ⟨Or.inr hx, Nat.not_odd_iff_even.mpr (hTe x hx)⟩
    have hSodd_eq : (Finset.univ.image fun v : A₁ => ((v.1, (a₁ v).1) : G)) =
        (Finset.univ.image fun v : A₂ => ((v.1, (a₂ v).1) : G)) := by
      rw [← hfilt_odd A₁ a₁ T₁ (fun x hx => (hT1m x hx).2),
          ← hfilt_odd A₂ a₂ T₂ (fun x hx => (hT2m x hx).2), hSet]
    have hT_eq : T₁ = T₂ := by
      rw [← hfilt_even A₁ a₁ T₁ (fun x hx => (hT1m x hx).2),
          ← hfilt_even A₂ a₂ T₂ (fun x hx => (hT2m x hx).2), hSet]
    have hA_eq : A₁ = A₂ := by
      have hfst (A : Finset (Fin m → ZMod 2)) (a : A → OddZ) :
          (Finset.univ.image fun v : A => ((v.1, (a v).1) : G)).image Prod.fst = A := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hvw⟩ => hvw ▸ hw,
          fun hv => ⟨(v, (a ⟨v, hv⟩).1), ⟨v, hv, rfl⟩, rfl⟩⟩
      rw [← hfst A₁ a₁, ← hfst A₂ a₂, hSodd_eq]
    have hV_span (V : Submodule (ZMod 2) (Fin m → ZMod 2)) (T : Finset G)
        (hTm : ∀ x ∈ T, x.1 ∈ V ∧ Even x.2.val)
        (hTc : ∀ g : G, g.1 ∈ V → Even g.2.val → coverCount (fun x : T => (x : G)) g = 1) :
        Submodule.span (ZMod 2) {v | ∃ x ∈ T, v = x.1} = V := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact (hTm x hx).1
      · intro v hv
        have hpos : 0 < coverCount (fun x : T => (x : G)) (v, 0) := by
          rw [hTc (v, 0) hv (by simp)]; exact Nat.one_pos
        obtain ⟨J, hJ⟩ := Finset.card_pos.mp hpos
        have hsum : ∑ x ∈ J, (x : G).1 = v := by
          rw [← Prod.fst_sum]; exact congrArg Prod.fst (Finset.mem_filter.mp hJ).2
        rw [← hsum]
        exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨x.1, x.2, rfl⟩
    have hV_eq : V₁ = V₂ := by
      rw [← hV_span V₁ T₁ hT1m hT1c, ← hV_span V₂ T₂ hT2m hT2c, hT_eq]
    subst hA_eq; subst hV_eq; subst hT_eq
    have ha_eq : a₁ = a₂ := by
      funext v
      have hv : ((v.1, (a₁ v).1) : G) ∈ Finset.univ.image fun w : A₁ => ((w.1, (a₂ w).1) : G) := by
        rw [← hSodd_eq]
        exact Finset.mem_image_of_mem (fun w : A₁ => ((w.1, (a₁ w).1) : G)) (Finset.mem_univ v)
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hv
      have hwv : w = v := Subtype.ext (congrArg Prod.fst hw)
      subst hwv
      exact Subtype.ext (congrArg Prod.snd hw).symm
    subst ha_eq
    rfl
  have hfrom_surj : Function.Surjective fromParam := by
    intro S
    have h := hfwd S
    let Sodd := S.1.filter fun x => Odd x.2.val
    let Seven := S.1.filter fun x => ¬ Odd x.2.val
    let A := Sodd.image Prod.fst
    let V := Submodule.span (ZMod 2) {v | ∃ x ∈ Seven, v = x.1}
    let a : A → OddZ := fun v =>
      ⟨(Classical.choose (Finset.mem_image.mp v.2)).2,
       (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_image.mp v.2)).1).2⟩
    refine ⟨⟨⟨A, h.1, h.2.1⟩, a, ⟨V, h.2.2.2.1, h.2.2.2.2.1⟩,
      ⟨Seven, fun x hx => ⟨Submodule.subset_span ⟨x, hx, rfl⟩,
        Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hx).2⟩, h.2.2.2.2.2⟩⟩, ?_⟩
    apply Subtype.ext
    ext x
    simp only [fromParam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Subtype.exists, Seven, Finset.mem_filter]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨hxS, _⟩)
      · have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
        have hx_eq : (v, (a ⟨v, hv⟩).1) = Classical.choose (Finset.mem_image.mp hv) :=
          Prod.ext hspec.2.symm rfl
        rw [hx_eq]
        exact (Finset.mem_filter.mp hspec.1).1
      · exact hxS
    · intro hxS
      by_cases hxO : Odd x.2.val
      · left
        have hx_mem : x ∈ Sodd := Finset.mem_filter.mpr ⟨hxS, hxO⟩
        have hv : x.1 ∈ A := Finset.mem_image_of_mem Prod.fst hx_mem
        refine ⟨x.1, hv, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
        have heq := h.2.2.1 hspec.1 hx_mem hspec.2
        have hsnd : (a ⟨x.1, hv⟩).1 = x.2 := congrArg Prod.snd heq
        exact Prod.ext rfl hsnd
      · exact Or.inr ⟨hxS, hxO⟩
  -- Compute Nat.card Param without synthesizing Fintype on subtypes of Submodule.
  have hcard_nat :
      Nat.card {S : Finset G //
        IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = k + 1} =
      Fintype.card {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A} *
        (2 ^ ((k + 1) * (n - 1)) * (2 ^ (k * (m - k)) *
          count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))))) := by
    have : Finite (Submodule (ZMod 2) (Fin m → ZMod 2)) :=
      Finite.of_injective (fun V : Submodule (ZMod 2) (Fin m → ZMod 2) => (V : Set (Fin m →
        ZMod 2)))
        (fun _ _ h => SetLike.coe_injective h)
    let _ : Fintype (Submodule (ZMod 2) (Fin m → ZMod 2)) := Fintype.ofFinite _
    let _ : Fintype G := inferInstanceAs (Fintype ((Fin m → ZMod 2) × ZMod (2 ^ n)))
    let _ : Fintype OddZ := Subtype.fintype (fun z : ZMod (2 ^ n) => Odd z.val)
    rw [Nat.card_congr (Equiv.ofBijective fromParam ⟨hfrom_inj, hfrom_surj⟩).symm]
    dsimp only [Param]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber (A : {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A}) :
        Fintype.card ((A.1 → OddZ) ×
          (Σ V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) //
              dirSubspace A.1 ⊓ V = ⊥ ∧ dirSubspace A.1 ⊔ V = ⊤},
            {T : Finset G //
              (∀ x ∈ T, x.1 ∈ V.1 ∧ Even x.2.val) ∧
              (∀ g : G, g.1 ∈ V.1 → Even g.2.val → coverCount (fun x : T => (x : G)) g = 1)})) =
        2 ^ ((k + 1) * (n - 1)) * (2 ^ (k * (m - k)) *
          count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1)))) := by
      rw [Fintype.card_prod, Fintype.card_fun, hOddZ_card, Fintype.card_coe, A.2.1,
        ← pow_mul, mul_comm (n - 1), Fintype.card_sigma]
      congr 1
      obtain ⟨v₀, hv₀, hli⟩ := A.2.2
      have hU_rank : Module.finrank (ZMod 2) (dirSubspace A.1) = k := by
        rw [dirSubspace_eq_span_base hv₀]
        have hset : {x | ∃ v ∈ A.1.erase v₀, x = v + v₀} =
            Set.range (fun v : A.1.erase v₀ => (v : Fin m → ZMod 2) + v₀) := by
          ext y; simp [eq_comm]
        rw [hset, finrank_span_eq_card hli, Fintype.card_coe, Finset.card_erase_of_mem hv₀, A.2.1]
        omega
      have hV_rank (V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) //
          dirSubspace A.1 ⊓ V = ⊥ ∧ dirSubspace A.1 ⊔ V = ⊤}) :
          Module.finrank (ZMod 2) V.1 = m - k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (dirSubspace A.1) V.1
        rw [V.2.2, V.2.1, finrank_top, finrank_bot, add_zero, hU_rank,
          Module.finrank_pi, Fintype.card_fin] at hsum
        omega
      have hinner (V : {V : Submodule (ZMod 2) (Fin m → ZMod 2) //
          dirSubspace A.1 ⊓ V = ⊥ ∧ dirSubspace A.1 ⊔ V = ⊤}) :
          Fintype.card {T : Finset G //
            (∀ x ∈ T, x.1 ∈ V.1 ∧ Even x.2.val) ∧
            (∀ g : G, g.1 ∈ V.1 → Even g.2.val → coverCount (fun x : T => (x : G)) g = 1)} =
            count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))) := by
        rw [← Nat.card_eq_fintype_card]
        exact hcount_V V.1 (hV_rank V)
      simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, card_complements_zmod2 (dirSubspace A.1) hU_rank]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Cast to ℚ and substitute card_affIndep_mul_factorial.
  have haffQ : (Fintype.card {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A} : ℚ) =
      ((2 : ℚ) ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial := by
    have hnat := card_affIndep_mul_factorial m k
    rw [Nat.card_eq_fintype_card] at hnat
    have hfac_ne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hfac_ne]
    have hcast := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at hcast
    rw [hcast]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have him : i < m := (Finset.mem_range.mp hi).trans_le hkm
    have hle : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him.le
    rw [Nat.cast_sub hle]; push_cast; rfl
  rw [hcard_nat]
  push_cast
  rw [haffQ]
  ring

private theorem count_elem_prod_zmod_recurrence {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      2 ^ (m + n - 1) * count ((Fin m → ZMod 2) × ZMod (2 ^ (n - 1))) +
        ∑ k ∈ Finset.Icc 1 m,
          (2 ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
            2 ^ (k * (m - k)) * 2 ^ ((k + 1) * (n - 1)) *
            count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1))) := by
  classical
  let G := (Fin m → ZMod 2) × ZMod (2 ^ n)
  have hG_card : Fintype.card G = 2 ^ (m + n) := by
    rw [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card, ← pow_add]
  -- Every perfect cover of G has between 1 and m + 1 elements with odd second coordinate.
  have hodd_bounds : ∀ S : Finset G, IsPerfectCover S →
      1 ≤ (S.filter fun x => Odd x.2.val).card ∧ (S.filter fun x => Odd x.2.val).card ≤ m + 1 := by
    intro S hS
    have hScard : S.card = m + n := card_of_isPerfectCover hG_card hS
    have hge1 : 1 ≤ (S.filter fun x => Odd x.2.val).card := by
      by_contra h0
      have hemp : S.filter (fun x => Odd x.2.val) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have heven_all : ∀ x ∈ S, Even x.2.val := fun x hx =>
        Nat.not_odd_iff_even.mp fun ho =>
          Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨hx, ho⟩)
      -- Every subset sum has even second coordinate, contradicting coverCount (0, 1) = 1.
      have hpos : 0 < coverCount (fun x : S => (x : G)) (0, 1) := by rw [hS]; exact Nat.one_pos
      obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
      have hsum : ∑ x ∈ I, (x : G).2 = (1 : ZMod (2 ^ n)) := by
        rw [← Prod.snd_sum]
        exact congrArg Prod.snd (Finset.mem_filter.mp hI).2
      have hcast := congrArg (ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2)) hsum
      rw [map_sum, map_one] at hcast
      have hzero : ∑ x ∈ I, ZMod.castHom (dvd_pow_self 2 (by omega : n ≠ 0)) (ZMod 2) (x : G).2 =
        0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        obtain ⟨r, hr⟩ := heven_all x.1 x.2
        rw [hr, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      rw [hzero] at hcast
      exact zero_ne_one hcast
    have hle : (S.filter fun x => Odd x.2.val).card ≤ m + 1 := by
      let r := (S.filter fun x => Odd x.2.val).card
      have hr_le : r ≤ m + n := (Finset.card_filter_le _ _).trans hScard.le
      -- Index S with the r odd elements first and apply perfectCover_odd_even_span.
      let Sodd := S.filter fun x => Odd x.2.val
      let Seven := S.filter fun x => ¬ Odd x.2.val
      have hdisj : Disjoint Sodd Seven := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have heven_card : Seven.card = m + n - r := by
        have := Finset.card_union_of_disjoint hdisj
        rw [Finset.filter_union_filter_not_eq, hScard] at this
        change m + n = r + Seven.card at this; omega
      let eOdd : Fin r ≃ Sodd :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let eEven : Fin (m + n - r) ≃ Seven :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, heven_card])).symm
      let s : Fin (m + n) → G := fun i =>
        if hi : i.val < r then (eOdd ⟨i.val, hi⟩).1
        else (eEven ⟨i.val - r, by omega⟩).1
      have hs_bij : Function.Bijective (fun i : Fin (m + n) => (⟨s i, by
          dsimp only [s]; split_ifs with hi
          · exact (Finset.mem_filter.mp (eOdd ⟨i.val, hi⟩).2).1
          · exact (Finset.mem_filter.mp (eEven ⟨i.val - r, by omega⟩).2).1⟩ : S)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => ?_, by
          rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩
        have hval := congrArg Subtype.val hij
        dsimp only [s] at hval
        split_ifs at hval with hi hj
        · have h' := congrArg Fin.val (eOdd.injective (Subtype.ext hval))
          exact Fin.ext h'
        · exact (Finset.disjoint_left.mp hdisj (eOdd _).2 (hval ▸ (eEven _).2)).elim
        · exact (Finset.disjoint_left.mp hdisj (hval.symm ▸ (eOdd _).2) (eEven _).2).elim
        · have h' : i.val - r = j.val - r :=
            congrArg Fin.val (eEven.injective (Subtype.ext hval))
          exact Fin.ext (by omega)
      have hs_cov : IsPerfectMCover 1 s := fun g => by
        rw [← hS g, ← coverCount_reindex (Equiv.ofBijective _ hs_bij)]; rfl
      have hs_odd : ∀ i : Fin (m + n), Odd (s i).2.val ↔ i.val < r := by
        intro i; dsimp only [s]; split_ifs with hi
        · exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp (eOdd _).2).2⟩
        · exact ⟨fun h => ((Finset.mem_filter.mp (eEven _).2).2 h).elim, fun h => (hi h).elim⟩
      have hspan := perfectCover_odd_even_span (m := m) (n := n) (k := r - 1) (by omega) hs_cov
        (by intro i; rw [hs_odd i, show r - 1 + 1 = r by omega])
      have hU_le : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < r - 1 + 1 ∧
              v = (s ⟨0, by omega⟩).1 + (s i).1}) ≤ m := by
        simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le
          (Submodule.span (ZMod 2)
            {v | ∃ i : Fin (m + n), 1 ≤ i.val ∧ i.val < r - 1 + 1 ∧
              v = (s ⟨0, by omega⟩).1 + (s i).1})
      rw [hspan.1] at hU_le
      omega
    exact ⟨hge1, hle⟩
  -- Partition perfect covers by (S.filter (Odd ·.2.val)).card = k + 1 for k ∈ range (m + 1).
  have hpart : count G = ∑ k ∈ Finset.range (m + 1),
      (Finset.univ.filter fun S : Finset G =>
        IsPerfectCover S ∧ (S.filter fun x => Odd x.2.val).card = k + 1).card := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hS
        have hb := hodd_bounds S hS
        exact ⟨(S.filter fun x => Odd x.2.val).card - 1, by omega, hS, by omega⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      have hk1 := (Finset.mem_filter.mp h1).2.2
      have hk2 := (Finset.mem_filter.mp h2).2.2
      omega
  rw [hpart]
  push_cast
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · have h0 := card_elem_prod_zmod_filter_odd (m := m) (n := n) (k := 0) hn (Nat.zero_le m)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h0]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, zero_mul, pow_zero, one_mul, Nat.sub_zero]
    rw [← pow_add, show m + (n - 1) = m + n - 1 by omega]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_elem_prod_zmod_filter_odd hn (Finset.mem_Icc.mp hk).2

private theorem count_elem_prod_zmod_zero_left (n : ℕ) :
    count ((Fin 0 → ZMod 2) × ZMod (2 ^ n)) = 2 ^ (n * (n - 1) / 2) := by
  have e : (Fin 0 → ZMod 2) × ZMod (2 ^ n) ≃+ ZMod (2 ^ n) :=
    { toFun := Prod.snd
      invFun := fun y => (Fin.elim0, y)
      left_inv := fun ⟨x, y⟩ => Prod.ext (funext fun i => i.elim0) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  rw [count_addEquiv e, count_zmod_two_pow]

private theorem count_elem_prod_zmod_zero_right (m : ℕ) :
    count ((Fin m → ZMod 2) × ZMod (2 ^ 0)) = count (Fin m → ZMod 2) := by
  have e : (Fin m → ZMod 2) × ZMod (2 ^ 0) ≃+ (Fin m → ZMod 2) :=
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      left_inv := fun ⟨x, y⟩ => Prod.ext rfl (by
        have hy : y.val < 1 := by simpa using y.val_lt
        have hy0 : y.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero])
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact count_addEquiv e

/-- **Perfect covers of $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$.** Write $C(K)$ for the number
of perfect covers of a group $K$, and for natural numbers $m$ and $n$ let
$b_{m,n} = C((\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n})$. Then:
for every $m \ge 0$, $C((\mathbb{Z}_2)^m) \cdot m! = \prod_{i=0}^{m-1} (2^m - 2^i)$;
for all $m, n \ge 1$, writing $B_{m,k} = 2^m \prod_{i=0}^{k-1} (2^m - 2^i) / (k+1)!$ for
$1 \le k \le m$, we have $b_{m,n} = 2^{m+n-1} b_{m,n-1} +
\sum_{k=1}^{m} B_{m,k} \, 2^{k(m-k)} \, 2^{(k+1)(n-1)} \, b_{m-k,n-1}$;
and for every $m \ge 0$ there is a polynomial $q$ of degree $m$ with rational coefficients such
that $b_{m,n} = 2^{m(n-1)} \, 2^{n(n-1)/2} \, q(n)$ for all $n \ge 0$, where the power
$2^{m(n-1)}$ has an integer exponent (it is $2^{-m}$ at $n = 0$).

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 4
(`jis-2025-25.7.8-thm-4`). -/
public theorem count_elementary_prod_zmod_two_pow :
    (∀ m : ℕ, count (Fin m → ZMod 2) * m.factorial =
      ∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
        2 ^ (m + n - 1) * count ((Fin m → ZMod 2) × ZMod (2 ^ (n - 1))) +
          ∑ k ∈ Finset.Icc 1 m,
            (2 ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
              2 ^ (k * (m - k)) * 2 ^ ((k + 1) * (n - 1)) *
              count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1)))) ∧
    ∀ m : ℕ, ∃ q : Polynomial ℚ, q.natDegree = m ∧ ∀ n : ℕ,
      (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
        (2 : ℚ) ^ ((m : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) * q.eval (n : ℚ) := by
  refine ⟨count_elem_mul_factorial, fun m n hm hn => count_elem_prod_zmod_recurrence hm hn, ?_⟩
  -- Strong induction on m, keeping track of positive leading coefficient.
  suffices h : ∀ m : ℕ, ∃ q : Polynomial ℚ, q.natDegree = m ∧ 0 < q.leadingCoeff ∧
      ∀ n : ℕ, (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
        (2 : ℚ) ^ ((m : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) * q.eval (n : ℚ) by
    intro m; obtain ⟨q, hq, _, hev⟩ := h m; exact ⟨q, hq, hev⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨1, Polynomial.natDegree_one, by simp, fun n => ?_⟩
      rw [count_elem_prod_zmod_zero_left]
      simp
    | succ m' =>
      let m := m' + 1
      have hih : ∀ k ∈ Finset.Icc 1 m, ∃ q : Polynomial ℚ, q.natDegree = m - k ∧
        0 < q.leadingCoeff ∧
          ∀ n : ℕ, (count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
            (2 : ℚ) ^ (((m - k : ℕ) : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) *
              q.eval (n : ℚ) :=
        fun k hk => ih (m - k) (by have := (Finset.mem_Icc.mp hk).1; omega)
      choose qs hqs_deg hqs_lc hqs_ev using hih
      -- Define C_{m,k} = B_{m,k} * 2^((k-1)*(m-k)) > 0.
      let Ccoef (k : ℕ) : ℚ :=
        ((2 : ℚ) ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
          (2 : ℚ) ^ ((k - 1) * (m - k))
      have hC_pos (k : ℕ) (hk : k ∈ Finset.Icc 1 m) : 0 < Ccoef k := by
        have hk2 := (Finset.mem_Icc.mp hk).2
        have hprod_pos : 0 < ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i) := by
          clear hk
          induction k with
          | zero => simp
          | succ j ihj =>
            rw [Finset.prod_range_succ]
            have hlt : (2 : ℚ) ^ j < (2 : ℚ) ^ m := by
              exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
            exact mul_pos (ihj (by omega)) (by linarith)
        have hfac_pos : (0 : ℚ) < ((k + 1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        exact mul_pos (div_pos (mul_pos (by positivity) hprod_pos) hfac_pos) (by positivity)
      let R : Polynomial ℚ :=
        ∑ k ∈ (Finset.Icc 1 m).attach,
          Polynomial.C (Ccoef k.1) * (qs k.1 k.2).comp (Polynomial.X - 1)
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m'⟩
      have hR_deg : R.natDegree = m' ∧
          R.leadingCoeff = Ccoef 1 * (qs 1 h1mem).leadingCoeff := by
        let term (k : {x // x ∈ Finset.Icc 1 m}) : Polynomial ℚ :=
          Polynomial.C (Ccoef k.1) * (qs k.1 k.2).comp (Polynomial.X - 1)
        have hterm_deg (k : {x // x ∈ Finset.Icc 1 m}) :
            (term k).natDegree = m - k.1 ∧
            (term k).leadingCoeff = Ccoef k.1 * (qs k.1 k.2).leadingCoeff := by
          have hqne : qs k.1 k.2 ≠ 0 := fun h0 => by
            have := hqs_lc k.1 k.2; simp [h0] at this
          have hcomp_deg : ((qs k.1 k.2).comp (Polynomial.X - 1)).natDegree = m - k.1 := by
            rw [Polynomial.natDegree_comp, hqs_deg k.1 k.2,
              show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_sub_C,
              mul_one]
          have hcomp_lc : ((qs k.1 k.2).comp (Polynomial.X - 1)).leadingCoeff =
              (qs k.1 k.2).leadingCoeff := by
            rw [show (1 : Polynomial ℚ) = Polynomial.C 1 from rfl,
              Polynomial.leadingCoeff_comp
                (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
              Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
          have hCne : Ccoef k.1 ≠ 0 := (hC_pos k.1 k.2).ne'
          refine ⟨?_, ?_⟩
          · rw [Polynomial.natDegree_C_mul hCne, hcomp_deg]
          · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc]
        have hcoeff_m' : R.coeff m' = Ccoef 1 * (qs 1 h1mem).leadingCoeff := by
          change Polynomial.lcoeff ℚ m' R = _
          rw [map_sum, Finset.sum_eq_single ⟨1, h1mem⟩]
          · simp only [Polynomial.lcoeff_apply]
            have h1 := hterm_deg ⟨1, h1mem⟩
            have hm1 : m - 1 = m' := by omega
            change (term ⟨1, h1mem⟩).coeff m' = _
            rw [← hm1, ← h1.1, ← Polynomial.leadingCoeff, h1.2]
          · intro k _ hk1
            simp only [Polynomial.lcoeff_apply]
            have hk_gt : 1 < k.1 := by
              have := (Finset.mem_Icc.mp k.2).1
              have : k.1 ≠ 1 := fun h => hk1 (Subtype.ext h)
              omega
            have hk_le := (Finset.mem_Icc.mp k.2).2
            change (term k).coeff m' = 0
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hterm_deg k).1]; omega)
          · intro h; exact (h (Finset.mem_attach _ _)).elim
        have hle : R.natDegree ≤ m' := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le m', fun k _ => ?_⟩
          have := (Finset.mem_Icc.mp k.2).1
          change (term k).natDegree ≤ m'
          rw [(hterm_deg k).1]; omega
        have hne_coeff : R.coeff m' ≠ 0 := by
          rw [hcoeff_m']; exact mul_ne_zero (hC_pos 1 h1mem).ne' (hqs_lc 1 h1mem).ne'
        have hdeg : R.natDegree = m' :=
          le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne_coeff)
        exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff_m']⟩
      have hR_ne : R ≠ 0 := by
        intro h0
        have h1 := hR_deg.2
        rw [h0, Polynomial.leadingCoeff_zero] at h1
        have : (0 : ℚ) < Ccoef 1 * (qs 1 h1mem).leadingCoeff :=
          mul_pos (hC_pos 1 h1mem) (hqs_lc 1 h1mem)
        linarith
      obtain ⟨Q₀, hQ₀_diff, hQ₀_deg, _⟩ := exists_poly_backward_diff R
      have hQ₀_deg' : Q₀.natDegree = m := by rw [hQ₀_deg hR_ne, hR_deg.1]
      -- Adjust constant term so Q(0) matches n = 0: count(Fin m → ZMod 2) = 2^(-m) * Q(0).
      let val0 : ℚ := (2 : ℚ) ^ m * (count (Fin m → ZMod 2) : ℚ)
      let Q : Polynomial ℚ := Q₀ + Polynomial.C (val0 - Q₀.eval 0)
      have hQ_deg : Q.natDegree = m := by
        have hlt : (Polynomial.C (val0 - Q₀.eval 0)).natDegree < Q₀.natDegree := by
          rw [Polynomial.natDegree_C, hQ₀_deg']; exact Nat.succ_pos m'
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hQ₀_deg']
      have hQ_diff : Q - Q.comp (Polynomial.X - 1) = R := by
        simp only [Q, Polynomial.add_comp, Polynomial.C_comp]
        rw [show Q₀ + Polynomial.C (val0 - Q₀.eval 0) -
            (Q₀.comp (Polynomial.X - 1) + Polynomial.C (val0 - Q₀.eval 0)) =
            Q₀ - Q₀.comp (Polynomial.X - 1) by ring]
        exact hQ₀_diff
      have hQ_ev : ∀ n : ℕ, (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
          (2 : ℚ) ^ ((m : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) * Q.eval (n : ℚ) := by
        intro n
        induction n with
        | zero =>
          rw [count_elem_prod_zmod_zero_right]
          simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one, zpow_neg, zpow_natCast,
            zero_mul, Nat.zero_div, pow_zero, mul_one, Q, Polynomial.eval_add, Polynomial.eval_C,
            add_sub_cancel, val0]
          have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
          field_simp [hpos]
        | succ n' ihn =>
          have hrec := count_elem_prod_zmod_recurrence (m := m) (n := n' + 1) (Nat.succ_pos m')
            (Nat.succ_pos n')
          rw [hrec]
          have hsub : n' + 1 - 1 = n' := Nat.add_sub_cancel n' 1
          rw [hsub, ihn]
          have htri : (n' + 1) * n' / 2 = n' * (n' - 1) / 2 + n' := by
            have hev1 : Even (n' * (n' - 1)) := Nat.even_mul_pred_self n'
            have hev2 : Even ((n' + 1) * n') := by
              simpa [mul_comm] using Nat.even_mul_succ_self n'
            obtain ⟨a, ha⟩ := hev1
            obtain ⟨b, hb⟩ := hev2
            have hrel : (n' + 1) * n' = n' * (n' - 1) + 2 * n' := by
              cases n' with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; ring
            omega
          have hQstep : Q.eval ((n' + 1 : ℕ) : ℚ) = Q.eval (n' : ℚ) +
              ∑ k ∈ (Finset.Icc 1 m).attach, Ccoef k.1 * (qs k.1 k.2).eval (n' : ℚ) := by
            have h1 := congrArg (Polynomial.eval ((n' + 1 : ℕ) : ℚ)) hQ_diff
            have hevalR : R.eval ((n' + 1 : ℕ) : ℚ) =
                ∑ k ∈ (Finset.Icc 1 m).attach, Ccoef k.1 * (qs k.1 k.2).eval (n' : ℚ) := by
              change Polynomial.evalRingHom ((n' + 1 : ℕ) : ℚ) R = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
                Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            rw [hevalR, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_right] at h1
            rw [Nat.cast_add, Nat.cast_one]
            linarith
          rw [hQstep, htri, pow_add (2 : ℚ) (n' * (n' - 1) / 2) n']
          have hbase_ne : (2 : ℚ) ≠ 0 := by norm_num
          have hfirst : (2 : ℚ) ^ (m + n') * ((2 : ℚ) ^ ((m : ℤ) * ((n' : ℤ) - 1)) *
              (2 : ℚ) ^ (n' * (n' - 1) / 2) * Q.eval (n' : ℚ)) =
              (2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) *
                ((2 : ℚ) ^ (n' * (n' - 1) / 2) * (2 : ℚ) ^ n') * Q.eval (n' : ℚ) := by
            have hz : (2 : ℚ) ^ (m + n') * (2 : ℚ) ^ ((m : ℤ) * ((n' : ℤ) - 1)) =
                (2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) * (2 : ℚ) ^ n' := by
              rw [← zpow_natCast (2 : ℚ) (m + n'), ← zpow_natCast (2 : ℚ) n',
                ← zpow_add₀ hbase_ne, ← zpow_add₀ hbase_ne]
              congr 1; push_cast; ring
            calc (2 : ℚ) ^ (m + n') * ((2 : ℚ) ^ ((m : ℤ) * ((n' : ℤ) - 1)) *
                  (2 : ℚ) ^ (n' * (n' - 1) / 2) * Q.eval (n' : ℚ))
              _ = ((2 : ℚ) ^ (m + n') * (2 : ℚ) ^ ((m : ℤ) * ((n' : ℤ) - 1))) *
                    (2 : ℚ) ^ (n' * (n' - 1) / 2) * Q.eval (n' : ℚ) := by ring
              _ = ((2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) * (2 : ℚ) ^ n') *
                    (2 : ℚ) ^ (n' * (n' - 1) / 2) * Q.eval (n' : ℚ) := by rw [hz]
              _ = _ := by ring
          have hsum_eq : ∑ k ∈ Finset.Icc 1 m,
              (2 ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
                2 ^ (k * (m - k)) * 2 ^ ((k + 1) * n') *
                (count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ n')) : ℚ) =
              (2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) *
                ((2 : ℚ) ^ (n' * (n' - 1) / 2) * (2 : ℚ) ^ n') *
                ∑ k ∈ (Finset.Icc 1 m).attach, Ccoef k.1 * (qs k.1 k.2).eval (n' : ℚ) := by
            rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 m)]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hqs_ev k.1 k.2 n']
            have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
            have hkm : k.1 ≤ m := (Finset.mem_Icc.mp k.2).2
            have hz : (2 : ℚ) ^ (k.1 * (m - k.1)) * (2 : ℚ) ^ ((k.1 + 1) * n') *
                (2 : ℚ) ^ (((m - k.1 : ℕ) : ℤ) * ((n' : ℤ) - 1)) =
                (2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) * (2 : ℚ) ^ n' *
                  (2 : ℚ) ^ ((k.1 - 1) * (m - k.1)) := by
              rw [← zpow_natCast (2 : ℚ) (k.1 * (m - k.1)),
                ← zpow_natCast (2 : ℚ) ((k.1 + 1) * n'),
                ← zpow_natCast (2 : ℚ) n',
                ← zpow_natCast (2 : ℚ) ((k.1 - 1) * (m - k.1)),
                ← zpow_add₀ hbase_ne, ← zpow_add₀ hbase_ne,
                ← zpow_add₀ hbase_ne, ← zpow_add₀ hbase_ne]
              congr 1
              have hsub1 : ((k.1 - 1 : ℕ) : ℤ) = (k.1 : ℤ) - 1 := Int.ofNat_sub hk1
              have hsub2 : ((m - k.1 : ℕ) : ℤ) = (m : ℤ) - (k.1 : ℤ) := Int.ofNat_sub hkm
              push_cast
              rw [hsub1, hsub2]
              ring
            dsimp only [Ccoef]
            calc (2 ^ m * ∏ i ∈ Finset.range k.1, ((2 : ℚ) ^ m - 2 ^ i)) / (k.1 + 1).factorial *
                  2 ^ (k.1 * (m - k.1)) * 2 ^ ((k.1 + 1) * n') *
                  ((2 : ℚ) ^ (((m - k.1 : ℕ) : ℤ) * ((n' : ℤ) - 1)) *
                    2 ^ (n' * (n' - 1) / 2) * (qs k.1 k.2).eval (n' : ℚ))
              _ = (2 ^ m * ∏ i ∈ Finset.range k.1, ((2 : ℚ) ^ m - 2 ^ i)) / (k.1 + 1).factorial *
                    ((2 : ℚ) ^ (k.1 * (m - k.1)) * (2 : ℚ) ^ ((k.1 + 1) * n') *
                      (2 : ℚ) ^ (((m - k.1 : ℕ) : ℤ) * ((n' : ℤ) - 1))) *
                    2 ^ (n' * (n' - 1) / 2) * (qs k.1 k.2).eval (n' : ℚ) := by ring
              _ = (2 ^ m * ∏ i ∈ Finset.range k.1, ((2 : ℚ) ^ m - 2 ^ i)) / (k.1 + 1).factorial *
                    ((2 : ℚ) ^ ((m : ℤ) * (((n' + 1 : ℕ) : ℤ) - 1)) * (2 : ℚ) ^ n' *
                      (2 : ℚ) ^ ((k.1 - 1) * (m - k.1))) *
                    2 ^ (n' * (n' - 1) / 2) * (qs k.1 k.2).eval (n' : ℚ) := by rw [hz]
              _ = _ := by ring
          have hm_sub : m + (n' + 1) - 1 = m + n' := by omega
          rw [hm_sub, hfirst, hsum_eq]
          ring
      -- Q.leadingCoeff > 0 since Q(n) ≥ 0 for all n and deg Q = m ≥ 1.
      have hQ_lc_pos : 0 < Q.leadingCoeff := by
        have hnonneg : ∀ n : ℕ, 0 ≤ Q.eval (n : ℚ) := by
          intro n
          have hev := hQ_ev n
          have hpos : (0 : ℚ) < (2 : ℚ) ^ ((m : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) :=
            mul_pos (zpow_pos (by norm_num) _) (pow_pos (by norm_num) _)
          nlinarith [Nat.cast_nonneg (α := ℚ) (count ((Fin m → ZMod 2) × ZMod (2 ^ n)))]
        have hne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
          rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega)
        by_contra hle
        push Not at hle
        have hlt : Q.leadingCoeff < 0 := lt_of_le_of_ne hle hne
        let B : ℚ := ∑ i ∈ Finset.range m, |Q.coeff i|
        let q0 : ℚ := B / (-Q.leadingCoeff)
        let M : ℕ := max 1 (q0.num.toNat + 2)
        have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast le_max_left 1 (q0.num.toNat + 2)
        have hMB : B / (-Q.leadingCoeff) + 1 < M := by
          have hq0_le : q0 ≤ (q0.num.toNat : ℚ) := by
            have hq0_nonneg : 0 ≤ q0 := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (by linarith)
            have hnum_nonneg : 0 ≤ q0.num := Rat.num_nonneg.mpr hq0_nonneg
            have hnum_eq' : (q0.num.toNat : ℚ) = (q0.num : ℚ) := by
              exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
            rw [hnum_eq']
            conv_lhs => rw [← Rat.num_div_den q0]
            have hden1 : (1 : ℚ) ≤ (q0.den : ℚ) := by exact_mod_cast q0.den_pos
            exact (div_le_iff₀ (by positivity)).mpr
              (le_mul_of_one_le_right (by exact_mod_cast hnum_nonneg) hden1)
          have h2 : (q0.num.toNat : ℚ) + 2 ≤ M := by
            exact_mod_cast le_max_right 1 (q0.num.toNat + 2)
          change B / (-Q.leadingCoeff) ≤ (q0.num.toNat : ℚ) at hq0_le
          linarith
        have hev_M : Q.eval (M : ℚ) =
            Q.leadingCoeff * (M : ℚ) ^ m + ∑ i ∈ Finset.range m, Q.coeff i * (M : ℚ) ^ i := by
          rw [Polynomial.eval_eq_sum_range, hQ_deg, Finset.sum_range_succ, Polynomial.leadingCoeff,
            hQ_deg, add_comm]
        have htail : ∑ i ∈ Finset.range m, Q.coeff i * (M : ℚ) ^ i ≤ B * (M : ℚ) ^ m' := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow_le : (M : ℚ) ^ i ≤ (M : ℚ) ^ m' := pow_le_pow_right₀ hM1 hi'
          have h1 : Q.coeff i * (M : ℚ) ^ i ≤ |Q.coeff i| * (M : ℚ) ^ i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
        have hBM : B < (-Q.leadingCoeff) * (M : ℚ) := by
          have hneg : 0 < -Q.leadingCoeff := by linarith
          have := (div_lt_iff₀ hneg).mp (show B / (-Q.leadingCoeff) < M by linarith)
          linarith
        have hneg_eval : Q.eval (M : ℚ) < 0 := by
          rw [hev_M]
          have hMp : (0 : ℚ) < (M : ℚ) ^ m' := by positivity
          have : B * (M : ℚ) ^ m' < (-Q.leadingCoeff) * (M : ℚ) * (M : ℚ) ^ m' :=
            mul_lt_mul_of_pos_right hBM hMp
          have hpow_s : (M : ℚ) ^ m = (M : ℚ) * (M : ℚ) ^ m' := by rw [pow_succ']
          rw [hpow_s]
          linarith
        linarith [hnonneg M]
      exact ⟨Q, hQ_deg, hQ_lc_pos, hQ_ev⟩

/-! ### Part 4: Corollaries 25 and 26 -/

private theorem count_prod_comm {G K : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] : count (G × K) = count (K × G) :=
  count_addEquiv AddEquiv.prodComm

private theorem count_zmod_two_pow_prod_two (n : ℕ) :
    (count (ZMod (2 ^ n) × ZMod 2) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 1) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by
  induction n with
  | zero =>
    have h0 : count (ZMod (2 ^ 0) × ZMod 2) = 1 := by
      have hcomm : count (ZMod (2 ^ 0) × ZMod 2) = count (ZMod (2 ^ 1) × ZMod (2 ^ 0)) :=
        count_prod_comm
      rw [hcomm, count_zmod_two_pow_prod_zero]
      simp
    rw [h0]; norm_num
  | succ n ih =>
    have hrec := count_zmod_two_pow_prod_recurrence_eq (m := n + 1) (n := 1) le_rfl (by omega)
    have hrecQ : (count (ZMod (2 ^ (n + 1)) × ZMod 2) : ℚ) =
        (2 : ℚ) ^ (n + 1) * ((count (ZMod (2 ^ n) × ZMod 2) : ℚ) +
          2 * (count (ZMod (2 ^ (n + 1)) × ZMod (2 ^ 0)) : ℚ)) -
        3 * (2 : ℚ) ^ (2 * n) * (count (ZMod (2 ^ n) × ZMod (2 ^ 0)) : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hrec
      simp only [show n + 1 + 1 - 1 = n + 1 by omega,
        show 2 * (n + 1) + 2 * 1 - 4 = 2 * n by omega,
        Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
        Int.cast_ofNat] at this
      exact this
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      obtain ⟨a, ha⟩ := Nat.even_mul_pred_self n
      obtain ⟨b, hb⟩ := (by simpa [mul_comm] using Nat.even_mul_succ_self n : Even ((n + 1) * n))
      have hrel : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hrecQ, ih, count_zmod_two_pow_prod_zero, count_zmod_two_pow_prod_zero]
    push_cast
    rw [htri, pow_add (2 : ℚ) (n * (n - 1) / 2) n]
    have hbase : (2 : ℚ) ≠ 0 := by norm_num
    have hz1 : (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ ((n : ℤ) - 1) = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
      rw [← zpow_natCast (2 : ℚ) (n + 1), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz2 : (2 : ℚ) ^ ((n : ℤ) + 1 - 1) = (2 : ℚ) ^ n := by
      rw [add_sub_cancel_right, zpow_natCast]
    rw [hz2]
    calc (2 : ℚ) ^ (n + 1) * ((2 : ℚ) ^ ((n : ℤ) - 1) * (2 : ℚ) ^ (n * (n - 1) / 2) *
            ((n : ℚ) + 2) + 2 * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n)) -
          3 * (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n * (n - 1) / 2)
      _ = ((2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ ((n : ℤ) - 1)) * (2 : ℚ) ^ (n * (n - 1) / 2) *
            ((n : ℚ) + 2) + 2 * (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ n * (2 : ℚ) ^ (n * (n - 1) / 2) -
          3 * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) * (2 : ℚ) ^ (n * (n - 1) / 2) := by
          rw [two_mul, pow_add]; ring
      _ = ((2 : ℚ) ^ n * (2 : ℚ) ^ n) * (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) +
          4 * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) * (2 : ℚ) ^ (n * (n - 1) / 2) -
          3 * ((2 : ℚ) ^ n * (2 : ℚ) ^ n) * (2 : ℚ) ^ (n * (n - 1) / 2) := by
          rw [hz1, pow_succ]; ring
      _ = _ := by ring

private theorem count_zmod_two_pow_prod_four {n : ℕ} (hn : 1 ≤ n) :
    (count (ZMod (2 ^ n) × ZMod 4) : ℚ) =
      2 ^ (2 * n - 2) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) ^ 2 + 11 * n + 4) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction t with
  | zero =>
    have h1 : (count (ZMod (2 ^ 1) × ZMod 4) : ℚ) = 16 := by
      have hcomm : count (ZMod (2 ^ 1) × ZMod 4) = count (ZMod (2 ^ 2) × ZMod 2) := count_prod_comm
      rw [hcomm, count_zmod_two_pow_prod_two 2]
      norm_num
    rw [add_zero, h1]; norm_num
  | succ t ih =>
    let k := 1 + t
    have hk : 1 ≤ k := by omega
    change (count (ZMod (2 ^ k) × ZMod 4) : ℚ) =
      2 ^ (2 * k - 2) * 2 ^ (k * (k - 1) / 2) * ((k : ℚ) ^ 2 + 11 * k + 4) at ih
    have hrec := count_zmod_two_pow_prod_recurrence_eq (m := k + 1) (n := 2) (by omega) (by omega)
    have hrecQ : (count (ZMod (2 ^ (k + 1)) × ZMod 4) : ℚ) =
        (2 : ℚ) ^ (k + 2) * ((count (ZMod (2 ^ k) × ZMod 4) : ℚ) +
          2 * (count (ZMod (2 ^ (k + 1)) × ZMod 2) : ℚ)) -
        3 * (2 : ℚ) ^ (2 * k + 2) * (count (ZMod (2 ^ k) × ZMod 2) : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hrec
      simp only [show k + 1 + 2 - 1 = k + 2 by omega,
        show 2 * (k + 1) + 2 * 2 - 4 = 2 * k + 2 by omega,
        Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
        Int.cast_ofNat] at this
      exact this
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      obtain ⟨a, ha⟩ := Nat.even_mul_pred_self k
      obtain ⟨b, hb⟩ := (by simpa [mul_comm] using Nat.even_mul_succ_self k : Even ((k + 1) * k))
      have hrel : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases hk_eq : k with | zero => omega | succ r => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [show 1 + (t + 1) = k + 1 by omega, hrecQ, ih,
      count_zmod_two_pow_prod_two (k + 1), count_zmod_two_pow_prod_two k]
    simp only [Nat.add_sub_cancel]
    rw [htri, pow_add (2 : ℚ) (k * (k - 1) / 2) k]
    have hbase : (2 : ℚ) ≠ 0 := by norm_num
    have hz_k1 : (2 : ℚ) ^ (((k + 1 : ℕ) : ℤ) - 1) = (2 : ℚ) ^ k := by
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast]
    have hz_k : (2 : ℚ) ^ ((k : ℤ) - 1) = (2 : ℚ) ^ (k - 1) := by
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hz_k1, hz_k]
    have he1 : 2 * (k + 1) - 2 = 2 * k := by omega
    have he2 : k + 2 + (2 * k - 2) = 3 * k := by omega
    have he3 : 2 * k + 2 + (k - 1) = 3 * k + 1 := by omega
    rw [he1]
    have hp1 : (2 : ℚ) ^ (k + 2) * (2 : ℚ) ^ (2 * k - 2) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ k := by
      rw [← pow_add, ← pow_add, he2]; congr 1; omega
    have hp2 : (2 : ℚ) ^ (k + 2) * (2 * (2 : ℚ) ^ k) = 8 * (2 : ℚ) ^ (2 * k) := by
      rw [show (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k by rw [pow_add]; ring,
        show (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ k * (2 : ℚ) ^ k by rw [two_mul, pow_add]]
      ring
    have hp3 : (2 : ℚ) ^ (2 * k + 2) * (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ k := by
      rw [← pow_add, he3, pow_succ, show 3 * k = 2 * k + k by omega, pow_add]; ring
    push_cast
    calc (2 : ℚ) ^ (k + 2) * ((2 : ℚ) ^ (2 * k - 2) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4) +
            2 * ((2 : ℚ) ^ k * ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) * ((k : ℚ) + 1 + 2))) -
          3 * (2 : ℚ) ^ (2 * k +
            2) * ((2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (k * (k - 1) / 2) * ((k : ℚ) + 2))
      _ = ((2 : ℚ) ^ (k + 2) * (2 : ℚ) ^ (2 * k - 2)) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4) +
          ((2 : ℚ) ^ (k + 2) * (2 * (2 : ℚ) ^ k)) * ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) *
            ((k : ℚ) + 1 + 2) -
          3 * ((2 : ℚ) ^ (2 * k + 2) * (2 : ℚ) ^ (k - 1)) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) + 2) := by ring
      _ = ((2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ k) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4) +
          (8 * (2 : ℚ) ^ (2 * k)) * ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) *
            ((k : ℚ) + 1 + 2) -
          3 * (2 * (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ k) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) + 2) := by rw [hp1, hp2, hp3]
      _ = _ := by ring

private theorem count_zmod_two_pow_prod_eight {n : ℕ} (hn : 2 ≤ n) :
    (count (ZMod (2 ^ n) × ZMod 8) : ℚ) =
      2 ^ (3 * n - 3) * 2 ^ (n * (n - 1) / 2) *
        ((4 * (n : ℚ) ^ 3 + 108 * n ^ 2 + 512 * n - 384) / 3) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction t with
  | zero =>
    have h2 : (count (ZMod (2 ^ 2) × ZMod 8) : ℚ) = 5888 := by
      have hcomm : count (ZMod 4 × ZMod 8) = count (ZMod (2 ^ 3) × ZMod 4) := count_prod_comm
      have h3 := count_zmod_two_pow_prod_four (n := 3) (by omega)
      rw [show (2 : ℕ) ^ 2 = 4 by decide, hcomm, h3]
      norm_num
    rw [add_zero, h2]; norm_num
  | succ t ih =>
    let k := 2 + t
    have hk : 2 ≤ k := by omega
    change (count (ZMod (2 ^ k) × ZMod 8) : ℚ) =
      2 ^ (3 * k - 3) * 2 ^ (k * (k - 1) / 2) *
        ((4 * (k : ℚ) ^ 3 + 108 * k ^ 2 + 512 * k - 384) / 3) at ih
    have hrec := count_zmod_two_pow_prod_recurrence_eq (m := k + 1) (n := 3) (by omega) (by omega)
    have hrecQ : (count (ZMod (2 ^ (k + 1)) × ZMod 8) : ℚ) =
        (2 : ℚ) ^ (k + 3) * ((count (ZMod (2 ^ k) × ZMod 8) : ℚ) +
          2 * (count (ZMod (2 ^ (k + 1)) × ZMod 4) : ℚ)) -
        3 * (2 : ℚ) ^ (2 * k + 4) * (count (ZMod (2 ^ k) × ZMod 4) : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hrec
      simp only [show k + 1 + 3 - 1 = k + 3 by omega,
        show 2 * (k + 1) + 2 * 3 - 4 = 2 * k + 4 by omega,
        Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
        Int.cast_ofNat] at this
      exact this
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      obtain ⟨a, ha⟩ := Nat.even_mul_pred_self k
      obtain ⟨b, hb⟩ := (by simpa [mul_comm] using Nat.even_mul_succ_self k : Even ((k + 1) * k))
      have hrel : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases hk_eq : k with | zero => omega | succ r => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [show 2 + (t + 1) = k + 1 by omega, hrecQ, ih,
      count_zmod_two_pow_prod_four (n := k + 1) (by omega),
      count_zmod_two_pow_prod_four (n := k) (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [htri, pow_add (2 : ℚ) (k * (k - 1) / 2) k]
    have he0 : 3 * (k + 1) - 3 = 3 * k := by omega
    have he1 : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [he0, he1]
    have hp1 : (2 : ℚ) ^ (k + 3) * (2 : ℚ) ^ (3 * k - 3) = (2 : ℚ) ^ (3 * k) * (2 : ℚ) ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hp2 : (2 : ℚ) ^ (k + 3) * (2 * (2 : ℚ) ^ (2 * k)) = 16 * (2 : ℚ) ^ (3 * k) := by
      rw [show (2 : ℚ) ^ (k + 3) = 8 * (2 : ℚ) ^ k by rw [pow_add]; ring,
        show 3 * k = k + 2 * k by omega, pow_add]
      ring
    have hp3 : (2 : ℚ) ^ (2 * k + 4) * (2 : ℚ) ^ (2 * k - 2) =
        4 * (2 : ℚ) ^ (3 * k) * (2 : ℚ) ^ k := by
      rw [← pow_add, show 2 * k + 4 + (2 * k - 2) = 3 * k + k + 2 by omega, pow_add, pow_add]
      ring
    push_cast
    calc (2 : ℚ) ^ (k + 3) * ((2 : ℚ) ^ (3 * k - 3) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((4 * (k : ℚ) ^ 3 + 108 * k ^ 2 + 512 * k - 384) / 3) +
            2 * ((2 : ℚ) ^ (2 * k) * ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) *
              (((k : ℚ) + 1) ^ 2 + 11 * ((k : ℚ) + 1) + 4))) -
          3 * (2 : ℚ) ^ (2 * k + 4) * ((2 : ℚ) ^ (2 * k - 2) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4))
      _ = ((2 : ℚ) ^ (k + 3) * (2 : ℚ) ^ (3 * k - 3)) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((4 * (k : ℚ) ^ 3 + 108 * k ^ 2 + 512 * k - 384) / 3) +
          ((2 : ℚ) ^ (k + 3) * (2 * (2 : ℚ) ^ (2 * k))) *
            ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) *
            (((k : ℚ) + 1) ^ 2 + 11 * ((k : ℚ) + 1) + 4) -
          3 * ((2 : ℚ) ^ (2 * k + 4) * (2 : ℚ) ^ (2 * k - 2)) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4) := by ring
      _ = ((2 : ℚ) ^ (3 * k) * (2 : ℚ) ^ k) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((4 * (k : ℚ) ^ 3 + 108 * k ^ 2 + 512 * k - 384) / 3) +
          (16 * (2 : ℚ) ^ (3 * k)) * ((2 : ℚ) ^ (k * (k - 1) / 2) * (2 : ℚ) ^ k) *
            (((k : ℚ) + 1) ^ 2 + 11 * ((k : ℚ) + 1) + 4) -
          3 * (4 * (2 : ℚ) ^ (3 * k) * (2 : ℚ) ^ k) * (2 : ℚ) ^ (k * (k - 1) / 2) *
            ((k : ℚ) ^ 2 + 11 * k + 4) := by rw [hp1, hp2, hp3]
      _ = _ := by ring

/-- **Perfect covers of a cyclic 2-group times a cyclic group of order 2, 4 or 8.** Write
$C(K)$ for the number of perfect covers of a group $K$. For every $n \ge 0$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_2) = 2^{n-1} \, 2^{n(n-1)/2} \, (n + 2)$, where $2^{n-1}$
is an integer power of $2$ (equal to $1/2$ at $n = 0$). For every $n \ge 1$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_4) = 2^{2n-2} \, 2^{n(n-1)/2} \, (n^2 + 11n + 4)$.
For every $n \ge 2$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_8) =
2^{3n-3} \, 2^{n(n-1)/2} \, (4n^3 + 108n^2 + 512n - 384)/3$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 25
(`jis-2025-25.7.8-cor-25`). The record gives no range; the second identity fails at
`n = 0` (`C(ℤ₄) = 2`, formula `1`) and the third at `n = 0, 1` (`C(ℤ₈) = 8`, formula `-16`;
`C(ℤ₂ ⊕ ℤ₈) = 160`, formula `80`), matching Theorem 3's range `m ≥ n`. -/
public theorem count_zmod_two_pow_prod_small_special :
    (∀ n : ℕ, (count (ZMod (2 ^ n) × ZMod 2) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 1) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → (count (ZMod (2 ^ n) × ZMod 4) : ℚ) =
      2 ^ (2 * n - 2) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) ^ 2 + 11 * n + 4)) ∧
    ∀ n : ℕ, 2 ≤ n → (count (ZMod (2 ^ n) × ZMod 8) : ℚ) =
      2 ^ (3 * n - 3) * 2 ^ (n * (n - 1) / 2) *
        ((4 * (n : ℚ) ^ 3 + 108 * n ^ 2 + 512 * n - 384) / 3) :=
  ⟨count_zmod_two_pow_prod_two, fun _ hn => count_zmod_two_pow_prod_four hn,
    fun _ hn => count_zmod_two_pow_prod_eight hn⟩

private theorem count_elem_one_prod_zmod (n : ℕ) :
    (count ((Fin 1 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 1) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by
  have e : (Fin 1 → ZMod 2) × ZMod (2 ^ n) ≃+ ZMod (2 ^ n) × ZMod 2 :=
    { toFun := fun p => (p.2, p.1 0)
      invFun := fun q => (fun _ => q.2, q.1)
      left_inv := fun ⟨f, y⟩ => Prod.ext (funext fun i => by rw [Fin.eq_zero i]) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  rw [count_addEquiv e, count_zmod_two_pow_prod_two]

private theorem count_elem_two_prod_zmod (n : ℕ) :
    (count ((Fin 2 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 2) * 2 ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by
  induction n with
  | zero =>
    have h0 : count (Fin 2 → ZMod 2) = 3 := by
      have := count_elem_mul_factorial 2
      norm_num [Finset.prod_range_succ] at this
      omega
    rw [count_elem_prod_zmod_zero_right, h0]
    norm_num
  | succ n ih =>
    have hrec := count_elem_prod_zmod_recurrence (m := 2) (n := n + 1) (by omega) (by omega)
    rw [hrec]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    simp only [show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty]
    rw [ih, count_elem_one_prod_zmod n, count_elem_prod_zmod_zero_left n]
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      obtain ⟨a, ha⟩ := Nat.even_mul_pred_self n
      obtain ⟨b, hb⟩ := (by simpa [mul_comm] using Nat.even_mul_succ_self n : Even ((n + 1) * n))
      have hrel : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [htri, pow_add (2 : ℚ) (n * (n - 1) / 2) n]
    have hbase : (2 : ℚ) ≠ 0 := by norm_num
    have hz1 : (2 : ℚ) ^ (2 + n) * (2 : ℚ) ^ (2 * (n : ℤ) - 2) =
        (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * (2 : ℚ) ^ n := by
      rw [← zpow_natCast (2 : ℚ) (2 + n), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz2 : (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ ((n : ℤ) - 1) =
        (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * (2 : ℚ) ^ n / 2 := by
      rw [eq_div_iff hbase, ← zpow_natCast (2 : ℚ) (2 * n), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add_one₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz3 : (2 : ℚ) ^ (3 * n) = (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * (2 : ℚ) ^ n := by
      rw [← zpow_natCast (2 : ℚ) (3 * n), ← zpow_natCast (2 : ℚ) n, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    push_cast
    norm_num [Nat.factorial]
    have hstep1 : (2 : ℚ) ^ (2 + n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) =
        (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by
      calc (2 : ℚ) ^ (2 + n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
            (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12))
        _ = ((2 : ℚ) ^ (2 + n) * (2 : ℚ) ^ (2 * (n : ℤ) - 2)) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by ring
        _ = ((2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * (2 : ℚ) ^ n) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by rw [hz1]
        _ = _ := by ring
    have hstep2 : 12 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) =
        (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (6 * ((n : ℚ) + 2)) := by
      calc 12 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
            (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2))
        _ = 12 * ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ ((n : ℤ) - 1)) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by ring
        _ = 12 * ((2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * (2 : ℚ) ^ n / 2) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by rw [hz2]
        _ = _ := by ring
    have hstep3 : 4 * (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n * (n - 1) / 2) =
        (2 : ℚ) ^ (2 * ((n +
          1 : ℕ) : ℤ) - 2) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) * 4 := by
      rw [hz3]; ring
    have hnorm : (2 : ℚ) ^ (2 + n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) +
        (12 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
          (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) +
        4 * (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n * (n - 1) / 2)) =
        (2 : ℚ) ^ (2 * ((n + 1 : ℕ) : ℤ) - 2) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (3 * ((n : ℚ) + 1) ^ 2 + 13 * ((n : ℚ) + 1) + 12) := by
      rw [hstep1, hstep2, hstep3]; ring
    convert hnorm using 1; push_cast; ring

private theorem count_elem_three_prod_zmod (n : ℕ) :
    (count ((Fin 3 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (3 * (n : ℤ) - 3) * 2 ^ (n * (n - 1) / 2) *
        (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
  induction n with
  | zero =>
    have h0 : count (Fin 3 → ZMod 2) = 28 := by
      have := count_elem_mul_factorial 3
      norm_num [Finset.prod_range_succ, Nat.factorial] at this
      omega
    rw [count_elem_prod_zmod_zero_right, h0]
    norm_num
  | succ n ih =>
    have hrec := count_elem_prod_zmod_recurrence (m := 3) (n := n + 1) (by omega) (by omega)
    rw [hrec]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    simp only [show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty]
    rw [ih, count_elem_two_prod_zmod n, count_elem_one_prod_zmod n,
      count_elem_prod_zmod_zero_left n]
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      obtain ⟨a, ha⟩ := Nat.even_mul_pred_self n
      obtain ⟨b, hb⟩ := (by simpa [mul_comm] using Nat.even_mul_succ_self n : Even ((n + 1) * n))
      have hrel : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [htri, pow_add (2 : ℚ) (n * (n - 1) / 2) n]
    have hbase : (2 : ℚ) ≠ 0 := by norm_num
    have hz1 : (2 : ℚ) ^ (3 + n) * (2 : ℚ) ^ (3 * (n : ℤ) - 3) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n := by
      rw [← zpow_natCast (2 : ℚ) (3 + n), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz2 : (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (2 * (n : ℤ) - 2) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n / 4 := by
      rw [eq_div_iff (by norm_num : (4 : ℚ) ≠ 0),
        show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num,
        ← zpow_natCast (2 : ℚ) (2 * n), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz3 : (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ ((n : ℤ) - 1) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n / 2 := by
      rw [eq_div_iff hbase, ← zpow_natCast (2 : ℚ) (3 * n), ← zpow_natCast (2 : ℚ) n,
        ← zpow_add₀ hbase, ← zpow_add_one₀ hbase, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    have hz4 : (2 : ℚ) ^ (4 * n) = (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n := by
      rw [← zpow_natCast (2 : ℚ) (4 * n), ← zpow_natCast (2 : ℚ) n, ← zpow_add₀ hbase]
      congr 1; push_cast; ring
    push_cast
    norm_num [Nat.factorial]
    have hstep1 : (2 : ℚ) ^ (3 + n) * ((2 : ℚ) ^ (3 * (n : ℤ) - 3) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224)) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
      calc (2 : ℚ) ^ (3 + n) * ((2 : ℚ) ^ (3 * (n : ℤ) - 3) *
            (2 : ℚ) ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224))
        _ = ((2 : ℚ) ^ (3 + n) * (2 : ℚ) ^ (3 * (n : ℤ) - 3)) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
                ring
        _ = ((2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
            rw [hz1]
        _ = _ := by ring
    have hstep2 : 112 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (28 * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) := by
      calc 112 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
            (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12))
        _ = 112 * ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (2 * (n : ℤ) - 2)) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by ring
        _ = 112 * ((2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n / 4) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by rw [hz2]
        _ = _ := by ring
    have hstep3 : 224 * (2 : ℚ) ^ (3 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (112 * ((n : ℚ) + 2)) := by
      calc 224 * (2 : ℚ) ^ (3 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
            (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2))
        _ = 224 * ((2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ ((n : ℤ) - 1)) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by ring
        _ = 224 * ((2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * (2 : ℚ) ^ n / 2) *
              (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2) := by rw [hz3]
        _ = _ := by ring
    have hstep4 : 56 * (2 : ℚ) ^ (4 * n) * (2 : ℚ) ^ (n * (n - 1) / 2) =
        (2 : ℚ) ^ (3 * ((n +
          1 : ℕ) : ℤ) - 3) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) * 56 := by
      rw [hz4]; ring
    have hnorm : (2 : ℚ) ^ (3 + n) * ((2 : ℚ) ^ (3 * (n : ℤ) - 3) *
        (2 : ℚ) ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224)) +
        (112 * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * (n : ℤ) - 2) *
          (2 : ℚ) ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) +
        (224 * (2 : ℚ) ^ (3 * n) * ((2 : ℚ) ^ ((n : ℤ) - 1) *
          (2 : ℚ) ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) +
        56 * (2 : ℚ) ^ (4 * n) * (2 : ℚ) ^ (n * (n - 1) / 2))) =
        (2 : ℚ) ^ (3 * ((n + 1 : ℕ) : ℤ) - 3) * ((2 : ℚ) ^ (n * (n - 1) / 2) * (2 : ℚ) ^ n) *
          (28 * ((n : ℚ) + 1) ^ 3 + 196 * ((n : ℚ) + 1) ^ 2 + 392 * ((n : ℚ) + 1) + 224) := by
      rw [hstep1, hstep2, hstep3, hstep4]; ring
    convert hnorm using 1; push_cast; ring

/-- **Perfect covers of an elementary abelian group of order 4 or 8 times a cyclic 2-group.**
Write $C(K)$ for the number of perfect covers of a group $K$. For every $n \ge 0$,
$C((\mathbb{Z}_2)^2 \oplus \mathbb{Z}_{2^n}) = 2^{2n-2} \, 2^{n(n-1)/2} \, (3n^2 + 13n + 12)$
and
$C((\mathbb{Z}_2)^3 \oplus \mathbb{Z}_{2^n}) =
2^{3n-3} \, 2^{n(n-1)/2} \, (28n^3 + 196n^2 + 392n + 224)$,
where $2^{2n-2}$ and $2^{3n-3}$ are integer powers of $2$ (fractional at $n = 0$).

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 26
(`jis-2025-25.7.8-cor-26`). The record's third identity, for `(ℤ₂)^4 ⊕ ℤ_{2^n}`, is
omitted: it fails as printed at `n = 1` (`C((ℤ₂)^5) = 83328`, formula `72328`). -/
public theorem count_elementary_two_three_prod_zmod :
    (∀ n : ℕ, (count ((Fin 2 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 2) * 2 ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) ∧
    ∀ n : ℕ, (count ((Fin 3 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (3 * (n : ℤ) - 3) * 2 ^ (n * (n - 1) / 2) *
        (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) :=
  ⟨count_elem_two_prod_zmod, count_elem_three_prod_zmod⟩

end

end MetaMathlibExt
