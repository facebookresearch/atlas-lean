/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.MinusFiveIdealClass
public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/-!
# The seven-prime unit lattice in the field of discriminant minus twenty
-/

namespace MinusFiveSupport
open NumberField Module Ideal FractionalIdeal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
private abbrev O (K : Type*) [Field K] :=
  NumberField.RingOfIntegers K

private abbrev Pid {A : Type*} [CommRing A] (x : A) : Ideal A :=
  Ideal.span { x }

private lemma coords (hK : finrank ℚ K = 2) (s : O K) (h : s ^ 2 = -5) :
    (∀ x : O K, ∃ a b : ℤ, x = (a : O K) + b * s) ∧
      (∀ a b : ℤ, Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 + 5 * b ^ 2) ∧
        ∀ u : (O K)ˣ, u.val = 1 ∨ u.val = -1 := by
  have hs : (s : K) ^ 2 = ((-5 : ℤ) : K) := by
    simpa only [map_pow, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat] using
      congrArg (algebraMap (O K) K) h
  have sf : Squarefree (-5 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (show Nat.Prime 5 by decide).squarefree
  have rep (x : O K) : ∃ a b : ℤ, x = (a : O K) + b * s := by
    obtain ⟨a, b, e⟩ := (mem_integralClosure_iff_of_sq_eq hK hs sf (by decide) x).mp x.2
    exact ⟨a, b, RingOfIntegers.ext (by simpa using e)⟩
  let v : Fin 2 → O K := ![1, s]
  have span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, ha⟩ := rep x; rw [ha]
    simpa [v, zsmul_eq_mul] using
      (add_mem
        (Submodule.smul_mem _ a (Submodule.subset_span (s := Set.range v) ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span (s := Set.range v) ⟨1, rfl⟩)))
  let E := basisOfTopLeSpanOfCardEqFinrank v span (by simp [RingOfIntegers.rank, hK])
  have B (i : Fin 2) : E i = v i := by simp [E]
  have N (a b : ℤ) : Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 + 5 * b ^ 2 := by
    let x : O K := a + b * s
    have h0 : x * E 0 = a • E 0 + b • E 1 := by simp [B, x, v, zsmul_eq_mul]
    have h1 : x * E 1 = (-5 * b) • E 0 + a • E 1 := by
      simp only [B, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, x]
      linear_combination (b : O K) * h
    change Algebra.norm ℤ x = _; rw [Algebra.norm_eq_matrix_det E, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
    norm_num; ring
  refine ⟨rep, N, ?_⟩; intro u; obtain ⟨a, b, e⟩ := rep u.val
  have unit := u.isUnit.map (Algebra.norm ℤ); rw [e, N, Int.isUnit_iff] at unit
  have zero : b = 0 := by
    by_contra n
    rcases unit with x | x <;> nlinarith [sq_pos_of_ne_zero n, sq_nonneg a]
  subst b; norm_num at unit e
  have A : a = 1 ∨ a = -1 := unit.resolve_right (by nlinarith [sq_nonneg a])
  rcases A with x | x <;> simp [e, x]

private lemma bivalent {A : Type*} [CommRing A] (x y p k : A) (xy : x * y = 2 * p)
    (odd : p - 2 * k = 1) :
    Ideal.span ({ 2, x } : Set A) * Ideal.span ({ p, x } : Set A) = Pid x := by
  let L := Ideal.span ({ 2, x } : Set A); let M := Ideal.span ({ p, x } : Set A)
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_singleton]
    exact ⟨⟨y, xy.symm⟩, dvd_mul_left _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h₁ : x * p ∈ L * M :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h₂ : 2 * x ∈ L * M :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have z : x * p - k * (2 * x) ∈ L * M :=
      (L * M).sub_mem h₁ ((L * M).mul_mem_left k h₂)
    convert z using 1; linear_combination -x * odd

private lemma samePair {A : Type*} [CommRing A] (s x a b c d : A)
    (h : x = a * 2 + b * (1 + s)) (j : 1 + s = c * 2 + d * x) :
    Ideal.span ({ 2, x } : Set A) = Ideal.span ({2, 1 + s} : Set A) := by
  have inc (u v a b : A) (e : u = a * 2 + b * v) :
    Ideal.span ({ 2, u } : Set A) ≤ Ideal.span ({ 2, v } : Set A) := by
    rw [Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨Ideal.subset_span (by simp), ?_⟩; rw [e]
    exact
      add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  exact le_antisymm (inc _ _ _ _ h) (inc _ _ _ _ j)

private def nums {A : Type*} [CommRing A] (s : A) : Fin 7 → A :=
  ![2, 1 + s, 1 - s, 3 + s, 3 - s, s, 11]

private def ideals {A : Type*} [CommRing A] (s : A) : Fin 7 → Ideal A :=
  ![Ideal.span {2, 1 + s}, Ideal.span {3, 1 + s}, Ideal.span {3, 1 - s},
    Ideal.span {7, 3 + s}, Ideal.span {7, 3 - s}, Pid s, Pid 11]

private lemma identities {A : Type*} [CommRing A] (s : A) (hs : s ^ 2 = -5) (i : Fin 4) :
    ideals s 0 * ideals s ⟨i.val + 1, by omega⟩ = Pid (nums s ⟨i.val + 1, by omega⟩) := by
  fin_cases i
  · exact bivalent (1 + s) (1 - s) 3 1 (by linear_combination -hs) (by ring)
  · have eq := samePair s (1 - s) 1 (-1) 1 (-1) (by ring) (by ring)
    rw [← show Ideal.span ({2, 1 + s} : Set A) = ideals s 0 from rfl, ← eq]
    exact bivalent (1 - s) (1 + s) 3 1 (by linear_combination -hs) (by ring)
  · have eq := samePair s (3 + s) 1 1 (-1) 1 (by ring) (by ring)
    rw [← show Ideal.span ({2, 1 + s} : Set A) = ideals s 0 from rfl, ← eq]
    exact bivalent (3 + s) (3 - s) 7 3 (by linear_combination -hs) (by ring)
  · have eq := samePair s (3 - s) 2 (-1) 2 (-1) (by ring) (by ring)
    rw [← show Ideal.span ({2, 1 + s} : Set A) = ideals s 0 from rfl, ← eq]
    exact bivalent (3 - s) (3 + s) 7 3 (by linear_combination -hs) (by ring)

private abbrev L (K : Type*) [Field K] :=
  (FractionalIdeal (O K)⁰ K)ˣ

private def basisVec (w : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![2 * w 0 + w 1 + w 2 + w 3 + w 4, w 1, w 2, w 3, w 4, w 5, w 6]

private def normVec (w : Fin 7 → ℤ) : Fin 5 → ℤ :=
  ![2 * w 0 + w 1 + w 2 + w 3 + w 4, w 1 + w 2, w 5, w 3 + w 4, 2 * w 6]

private def evenSum (v : Fin 7 → ℤ) : Prop :=
  Even (v 0 + v 1 + v 2 + v 3 + v 4)

private def reprVec (v : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![(v 0 - v 1 - v 2 - v 3 - v 4) / 2, v 1, v 2, v 3, v 4, v 5, v 6]

private lemma lattice (v : Fin 7 → ℤ) : (∃! w, basisVec w = v) ↔ evenSum v := by
  constructor
  · rintro ⟨w, rfl, _⟩; dsimp [evenSum, basisVec]
    exact ⟨w 0 + w 1 + w 2 + w 3 + w 4, by ring⟩
  · rintro ⟨k, h⟩; refine ⟨reprVec v, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [basisVec, reprVec]; omega
    · intro w e; have a := congrFun e 0; have b := congrFun e 1; have c := congrFun e 2
      have d := congrFun e 3; have f := congrFun e 4; have z := congrFun e 5
      have u := congrFun e 6; simp [basisVec] at a b c d f z u; funext i
      fin_cases i <;> simp [reprVec] <;> omega

private lemma normRange (v : Fin 5 → ℤ) :
    (∃ w, normVec w = v) ↔ Even (v 4) ∧ Even (v 0 + v 1 + v 3) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact
      ⟨⟨w 6, by simp [normVec]; ring⟩,
        ⟨w 0 + w 1 + w 2 + w 3 + w 4, by simp [normVec]; ring⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; refine ⟨![x - v 1 - v 3, v 1, 0, v 3, 0, v 2, y], ?_⟩
    funext i; fin_cases i <;> simp [normVec] <;> omega

private def weights (i : Fin 7) : ℕ :=
  (![2, 3, 3, 7, 7, 5, 121] : Fin 7 → ℕ) i

omit [NumberField K] in
private lemma normgens {s : O K}
    (N : ∀ a b : ℤ, Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 + 5 * b ^ 2) (i : Fin 7) :
    Algebra.norm ℤ (nums s i) = (![4, 6, 6, 14, 14, 5, 121] : Fin 7 → ℤ) i := by
  let a : Fin 7 → ℤ := ![2, 1, 1, 3, 3, 0, 11]
  let b : Fin 7 → ℤ := ![0, 1, -1, 1, -1, 1, 0]
  have eq : nums s i = (a i : O K) + (b i : O K) * s := by
    fin_cases i <;> simp [a, b, nums] <;> ring
  rw [eq, N]; fin_cases i <;> decide

private lemma idealdetails (hK : finrank ℚ K = 2) (s : O K) (hs : s ^ 2 = -5) :
    (ideals s 0) ^ 2 = Pid 2 ∧
      (∀ i, (ideals s i).absNorm = weights i) ∧
        (∀ i, (ideals s i).IsPrime) ∧
          (∀ i, (ideals s i) ∈ (Ideal (O K))⁰) ∧ Function.Injective (ideals s) := by
  obtain ⟨sq, abs0, hA, _, _⟩ := classGroup_generated_by_two_one_add_sqrt_neg_five hK s hs
  obtain ⟨_, N, _⟩ := coords hK s hs
  have ng (i : Fin 7) :
    (Pid (nums s i)).absNorm = (![4, 6, 6, 14, 14, 5, 121] : Fin 7 → ℕ) i := by
    rw [Ideal.absNorm_span_singleton, normgens N]; fin_cases i <;> decide
  have sizes (i : Fin 7) : (ideals s i).absNorm = weights i := by
    have sp (j : Fin 4) :
      2 * (ideals s ⟨j.val + 1, by omega⟩).absNorm =
        (![4, 6, 6, 14, 14, 5, 121] : Fin 7 → ℕ) ⟨j.val + 1, by omega⟩ := by
      have e := congrArg Ideal.absNorm (identities s hs j)
      rw [map_mul, show (ideals s 0).absNorm = 2 from abs0, ng] at e; exact e
    fin_cases i
    · exact abs0
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (sp 0)
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (sp 1)
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (sp 2)
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (sp 3)
    · exact ng 5
    · exact ng 6
  have sf : Squarefree (-5 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (show Nat.Prime 5 by decide).squarefree
  have hd : discr K = -20 := by
    have h : (s : K) ^ 2 = ((-5 : ℤ) : K) := by
      simpa only [map_pow, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat] using
        congrArg (algebraMap (O K) K) hs
    simpa using discr_eq_of_sq_eq hK h sf (by decide)
  have primes (i : Fin 7) : (ideals s i).IsPrime := by
    by_cases e : i = 6
    · subst i
      exact
        ((primeDecomposition_kroneckerSym_discr hK (by decide : Nat.Prime 11)).2.2
            (by rw [hd]; decide +kernel)).1
    · apply Ideal.isPrime_of_irreducible_absNorm; rw [sizes]
      exact (show ∀ j : Fin 7, j ≠ 6 → (weights j).Prime by decide) i e
  have nz (i : Fin 7) : ideals s i ∈ (Ideal (O K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero fun h =>
      (show ∀ j : Fin 7, weights j ≠ 0 by decide) i (by rw [← sizes, h]; simp)
  have diff (i j : Fin 7) (p : ℕ) (k : ℤ) (x y : O K) (ex : x ∈ ideals s i)
    (ey : y ∈ ideals s j) (ep : (p : O K) ∈ ideals s i)
    (bez : (x + y) * k + (p : O K) = 1) : ideals s i ≠ ideals s j := by
    intro same
    rw [← same] at ey
    have h : (x + y) * k + p ∈ ideals s i :=
      add_mem (Ideal.mul_mem_right _ _ (add_mem ex ey)) ep
    exact (primes i).ne_top ((Ideal.eq_top_iff_one _).mpr (bez ▸ h))
  have dist3 : ideals s 1 ≠ ideals s 2 :=
    diff 1 2 3 (-1) (1 + s) (1 - s) (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) (by push_cast; ring)
  have dist7 : ideals s 3 ≠ ideals s 4 :=
    diff 3 4 7 (-1) (3 + s) (3 - s) (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) (by push_cast; ring)
  refine ⟨sq, sizes, primes, nz, ?_⟩; intro i j e
  have h : weights i = weights j := by rw [← sizes, ← sizes, e]
  have r :
    ∀ a b : Fin 7,
      weights a = weights b →
        a = b ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) :=
    by decide +kernel
  rcases r i j h with z | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact z
  all_goals tauto

private def pp {G : Type*} [CommGroup G] (p : Fin 7 → G) (v : Fin 7 → ℤ) : G :=
  ∏ i, p i ^ v i

private lemma expand {G : Type*} [CommGroup G] (p : Fin 7 → G) (v : Fin 7 → ℤ) :
    pp p v =
      (p 0) ^ (v 0) * (p 1) ^ (v 1) * (p 2) ^ (v 2) * (p 3) ^ (v 3) * (p 4) ^ (v 4) *
          (p 5) ^ (v 5) *
        (p 6) ^ (v 6) :=
  by simp [pp, Fin.prod_univ_succ, mul_assoc]

private lemma prodFormula {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (x : Fin 7 → G) (J : Fin 7 → H) (eq0 : f (x 0) = J 0 ^ 2)
    (eqs :
      ∀ i : Fin 4,
        let j : Fin 7 := ⟨i.val + 1, by omega⟩
        f (x j) = J 0 * J j)
    (eq5 : f (x 5) = J 5) (eq6 : f (x 6) = J 6) (w : Fin 7 → ℤ) :
    f (pp x w) = pp J (basisVec w) := by
  have eq1 := eqs 0; have eq2 := eqs 1; have eq3 := eqs 2; have eq4 := eqs 3
  change f (x 1) = J 0 * J 1 at eq1; change f (x 2) = J 0 * J 2 at eq2
  change f (x 3) = J 0 * J 3 at eq3; change f (x 4) = J 0 * J 4 at eq4
  rw [expand, expand]; simp only [map_mul, map_zpow, eq0, eq1, eq2, eq3, eq4, eq5, eq6]
  simp [basisVec, pow_two, mul_zpow, zpow_add, two_mul]; ac_rfl

private lemma classTest {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (x : Fin 7 → G) (J : Fin 7 → H) (eq0 : f (x 0) = J 0 ^ 2)
    (eqs :
      ∀ i : Fin 4,
        let j : Fin 7 := ⟨i.val + 1, by omega⟩
        f (x j) = J 0 * J j)
    (eq5 : f (x 5) = J 5) (eq6 : f (x 6) = J 6) {C : Type*} [CommGroup C] (c : H →* C)
    (tr : ∀ u, c (f u) = 1) (ord : orderOf (c (J 0)) = 2) (v : Fin 7 → ℤ) :
    pp J v ∈ f.range ↔ evenSum v := by
  constructor
  · rintro ⟨z, hz⟩; have one : c (J 0) ^ 2 = 1 := by rw [← map_pow, ← eq0, tr]
    have inv : (c (J 0))⁻¹ = c (J 0) := by
      apply inv_eq_of_mul_eq_one_left
      simpa [pow_two] using one
    have e (i : Fin 4) :
      let j : Fin 7 := ⟨i.val + 1, by omega⟩
      c (J j) = c (J 0) := by
      dsimp only; have h := congrArg c (eqs i); rw [tr, map_mul] at h
      exact (inv_eq_of_mul_eq_one_right h.symm).symm.trans inv
    have e5 : c (J 5) = 1 := eq5 ▸ tr _; have e6 : c (J 6) = 1 := eq6 ▸ tr _
    have h := congrArg c hz; rw [tr, expand] at h
    simp only [map_mul, map_zpow, show c (J 1) = _ from e 0, show c (J 2) = _ from e 1,
      show c (J 3) = _ from e 2, show c (J 4) = _ from e 3, e5, e6, one_zpow,
      mul_one] at h
    have hh : (c (J 0)) ^ (v 0 + v 1 + v 2 + v 3 + v 4) = 1 := by
      simpa only [zpow_add, mul_assoc] using h.symm
    have dv := (orderOf_dvd_iff_zpow_eq_one.mpr hh); rw [ord] at dv
    exact even_iff_two_dvd.mpr dv
  · intro h; obtain ⟨w, e, _⟩ := (lattice v).mpr h
    exact ⟨pp x w, e ▸ prodFormula f x J eq0 eqs eq5 eq6 w⟩

private lemma embPrincipal (u : Kˣ) : ClassGroup.mk K (toPrincipalIdeal (O K) K u) = 1 :=
  ClassGroup.mk_eq_one_iff.mpr
    ⟨u.val, by
      rw [show
          ((toPrincipalIdeal (O K) K u : (FractionalIdeal (O K)⁰ K)ˣ) :
              FractionalIdeal (O K)⁰ K) =
            _
          from coe_toPrincipalIdeal u,
        coeToSubmodule_spanSingleton]⟩

private lemma sameSpan {a b : Kˣ} (sg : ∀ u : (O K)ˣ, u.val = 1 ∨ u.val = -1) :
    toPrincipalIdeal (O K) K a = toPrincipalIdeal (O K) K b ↔ b = a ∨ b = -a := by
  rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    spanSingleton_eq_spanSingleton]
  constructor
  · rintro ⟨u, hu⟩; change ((u.val : O K) : K) * a.val = b.val at hu
    rcases sg u with e | e <;> rw [e] at hu
    · left; apply Units.ext; simpa using hu.symm
    · right; apply Units.ext; simpa using hu.symm
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by simp⟩

private lemma independent {O : Type*} [CommRing O] [IsDedekindDomain O] {F : Type*}
    [Field F] [Algebra O F] [IsFractionRing O F] (p : Fin 7 → (Ideal O)⁰)
    (pr : ∀ i, (p i).val.IsPrime) (inj : Function.Injective p) :
    Function.Injective (pp (fun i => FractionalIdeal.mk0 F (p i))) := by
  classical
  let V (i : Fin 7) : IsDedekindDomain.HeightOneSpectrum O :=
    ⟨(p i).val, pr i, mem_nonZeroDivisors_iff_ne_zero.mp (p i).property⟩
  have coeff (v : Fin 7 → ℤ) (j : Fin 7) :
    FractionalIdeal.count F (V j) (pp (fun i => FractionalIdeal.mk0 F (p i)) v).val =
      v j := by
    change
      FractionalIdeal.count F (V j)
          (Units.coeHom _ (∏ i, FractionalIdeal.mk0 F (p i) ^ v i)) =
        _
    rw [map_prod]
    simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0]
    rw [FractionalIdeal.count_prod]
    on_goal 2 =>
      intro i _
      exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (p i).2))
    have one (i : Fin 7) :
      FractionalIdeal.count F (V j) ((p i).val : FractionalIdeal O⁰ F) =
        if i = j then 1 else 0 := by
      rw [show ((p i).val : FractionalIdeal O⁰ F) = (V i).asIdeal from rfl,
        FractionalIdeal.count_maximal]
      congr 1
      exact
        propext
          ⟨fun e =>
            inj (Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e)),
            fun e => congrArg V e⟩
    simp only [FractionalIdeal.count_zpow, one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  intro v w h; funext j; rw [← coeff v j, h, coeff]

private def primesQ : Fin 5 → ℕ :=
  ![2, 3, 5, 7, 11]

private lemma normExps (s : O K) (x : Fin 7 → Kˣ)
    (X : ∀ i, (x i).val = ((nums s i : O K) : K))
    (N : ∀ a b : ℤ, Algebra.norm ℤ ((a : O K) + b * s) = a ^ 2 + 5 * b ^ 2)
    (w : Fin 7 → ℤ) (i : Fin 5) :
    padicValRat (primesQ i) (Algebra.norm ℚ ((pp x w).val)) = normVec w i := by
  let p := primesQ i
  let _supportRatPrime : Fact (Nat.Prime p) := ⟨(by fin_cases i <;> decide)⟩
  have norm (j : Fin 7) :
    Algebra.norm ℚ (x j).val = (![4, 6, 6, 14, 14, 5, 121] : Fin 7 → ℚ) j := by
    rw [X, ← Algebra.coe_norm_int, normgens N]; fin_cases j <;> rfl
  let form : Fin 5 → Fin 7 → ℤ :=
    ![![2, 1, 1, 1, 1, 0, 0], ![0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 2]]
  have val (j : Fin 7) : padicValRat p (Algebra.norm ℚ (x j).val) = form i j := by
    let ns : Fin 7 → ℕ := ![4, 6, 6, 14, 14, 5, 121]
    have hn : (Algebra.norm ℚ) (x j).val = (ns j : ℚ) := by rw [norm]; fin_cases j <;> rfl
    rw [hn, padicValRat.of_nat, Nat.multiplicity_eq_factorization _supportRatPrime.out]
    fin_cases i <;> fin_cases j <;> decide +kernel
  let e : Kˣ →* Multiplicative ℤ :=
    { toFun := fun z => Multiplicative.ofAdd (padicValRat p (Algebra.norm ℚ z.val)),
      map_one' := by simp,
      map_mul' := by
        intro z t; apply Multiplicative.toAdd.injective
        change padicValRat p (Algebra.norm ℚ (z.val * t.val)) = _ + _
        rw [map_mul,
          padicValRat.mul ((Algebra.norm_ne_zero_iff).mpr z.ne_zero)
            ((Algebra.norm_ne_zero_iff).mpr t.ne_zero)]
        rfl }
  have prod :=
    congrArg Multiplicative.toAdd (map_prod e (fun j : Fin 7 => x j ^ w j) Finset.univ)
  simp only [map_zpow, toAdd_prod, toAdd_zpow] at prod
  change
    padicValRat p (Algebra.norm ℚ (pp x w).val) =
      ∑ j, w j • padicValRat p (Algebra.norm ℚ (x j).val) at prod
  rw [prod]; simp_rw [val]
  fin_cases i <;> simp [Fin.sum_univ_succ, form, normVec] <;> ring

/-- **Units supported on seven primes in the field of discriminant minus twenty.**
Let $s^2=-5$ in a quadratic number field. Order the primes above two, three,
seven, five and eleven as follows: the dyadic prime first, the conjugate
pair at three dividing $1+s,1-s$, the pair at seven dividing $3+s,3-s$,
then the prime generated by $s$ and the inert prime generated by eleven.
Their norms are $2,3,3,7,7,5,121$.

For integer exponents $a,b,b',c,c',e,f$, the product of these prime powers
is principal precisely when $a+b+b'+c+c'$ is even. Its generators differ by
sign. One generator is the product of powers of $2,1+s,1-s,3+s,3-s,s,11$
with exponents $(a-b-b'-c-c')/2,b,b',c,c',e,f$, respectively. These
exponents are unique. Among positive rational numbers supported on
$2,3,5,7,11$, the norm image has even valuation at eleven and even sum of
valuations at two, three and seven.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter4.pdf#page=9),
§4.3, problems 1–2; see also §3.4, problems 1–5 and §5.3, problem 3 (not read; unverified).
The exercises pose the ideal factorizations and class number; the full
valuation lattice, generators and norm image are deductions. -/
public theorem seven_prime_unit_valuations_in_the_minus_five_field (hK : finrank ℚ K = 2)
    (s : 𝓞 K) (hs : s ^ 2 = -5) :
    let J : Fin 7 → Ideal (𝓞 K) :=
      ![Ideal.span {2, 1 + s}, Ideal.span {3, 1 + s}, Ideal.span {3, 1 - s},
        Ideal.span {7, 3 + s}, Ideal.span {7, 3 - s}, Ideal.span { s },
        Ideal.span { 11 }]
    let N : Fin 7 → 𝓞 K := ![2, 1 + s, 1 - s, 3 + s, 3 - s, s, 11]
    ∃ (P : Fin 7 → (Ideal (𝓞 K))⁰) (x : Fin 7 → Kˣ),
      (∀ i,
          (P i).val = J i ∧
            (J i).IsPrime ∧
              (J i).absNorm = (![2, 3, 3, 7, 7, 5, 121] : Fin 7 → ℕ) i ∧
                (x i).val = (N i : K)) ∧
        let I (v : Fin 7 → ℤ) := (∏ i, FractionalIdeal.mk0 K (P i) ^ v i)
        let G (w : Fin 7 → ℤ) := ∏ i, x i ^ w i
        Function.Injective I ∧
          (∀ v,
              (I v ∈ (toPrincipalIdeal (𝓞 K) K).range ↔
                  Even (v 0 + v 1 + v 2 + v 3 + v 4)) ∧
                (Even (v 0 + v 1 + v 2 + v 3 + v 4) →
                  let w : Fin 7 → ℤ :=
                    ![(v 0 - v 1 - v 2 - v 3 - v 4) / 2, v 1, v 2, v 3, v 4, v 5, v 6]
                  (∀ b : Kˣ, toPrincipalIdeal (𝓞 K) K b = I v ↔ b = G w ∨ b = -(G w)) ∧
                    ∃! u : Fin 7 → ℤ, toPrincipalIdeal (𝓞 K) K (G u) = I v)) ∧
            (∀ q : Fin 5 → ℤ,
              (∃ w : Fin 7 → ℤ,
                  ∀ j,
                    padicValRat ((![2, 3, 5, 7, 11] : Fin 5 → ℕ) j)
                        (Algebra.norm ℚ (G w).val) =
                      q j) ↔
                Even (q 4) ∧ Even (q 0 + q 1 + q 3)) := by
  intro J N; obtain ⟨a2, sz, pr, nz, inj⟩ := idealdetails hK s hs
  obtain ⟨_, norm, sign⟩ := coords hK s hs
  let P (i : Fin 7) : (Ideal (𝓞 K))⁰ := ⟨J i, nz i⟩
  let U (i : Fin 7) : L K := FractionalIdeal.mk0 K (P i)
  let f := toPrincipalIdeal (𝓞 K) K
  have non (i : Fin 7) : ((N i : 𝓞 K) : K) ≠ 0 := by
    intro z
    have n : N i = 0 := RingOfIntegers.ext (by simpa using z); have nn := normgens norm i
    change Algebra.norm ℤ (N i) = _ at nn; rw [n, Algebra.norm_zero] at nn
    fin_cases i <;> contradiction
  let x (i : Fin 7) : Kˣ := Units.mk0 (N i : K) (non i)
  have eq (i : Fin 7) :
    ((f (x i) : L K) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Pid (N i) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    by rw [FractionalIdeal.coeIdeal_span_singleton]; exact coe_toPrincipalIdeal _
  have f0 : f (x 0) = U 0 ^ 2 := by
    apply Units.ext; rw [eq, Units.val_pow_eq_pow_val]
    change ↑(Pid (2 : 𝓞 K)) = (↑(ideals s 0) : FractionalIdeal (𝓞 K)⁰ K) ^ 2
    rw [← a2, FractionalIdeal.coeIdeal_pow]
  have fS (i : Fin 4) :
    let j : Fin 7 := ⟨i.val + 1, by omega⟩
    f (x j) = U 0 * U j := by
    intro j; apply Units.ext; rw [eq, Units.val_mul]
    change ↑(Pid (nums s j)) = ↑(ideals s 0) * (↑(ideals s j) : FractionalIdeal (𝓞 K)⁰ K)
    rw [← identities s hs i]; simp [j]
  have f5 : f (x 5) = U 5 := Units.ext (eq 5); have f6 : f (x 6) = U 6 := Units.ext (eq 6)
  have ord : orderOf (ClassGroup.mk K (U 0)) = 2 := by
    rw [ClassGroup.mk_mk0]
    obtain ⟨_, _, _, o, _⟩ := classGroup_generated_by_two_one_add_sqrt_neg_five hK s hs
    exact o
  have ind : Function.Injective (pp U) :=
    independent P pr (fun _ _ e => inj (congrArg Subtype.val e))
  have fm := prodFormula f x U f0 fS f5 f6
  refine ⟨P, x, fun i => ⟨rfl, pr i, sz i, rfl⟩, ind, ?_, ?_⟩
  · intro v
    refine ⟨classTest f x U f0 fS f5 f6 (ClassGroup.mk K) embPrincipal ord v, ?_⟩
    intro hv w
    have rep : basisVec w = v := by
      obtain ⟨z, h⟩ := hv
      funext i; fin_cases i <;> simp [basisVec, w]; omega
    have gen : f (pp x w) = pp U v := (fm w).trans (congrArg _ rep)
    refine ⟨?_, w, gen, ?_⟩
    · intro b; change f b = pp U v ↔ _; rw [← gen, eq_comm]; exact sameSpan sign
    · intro u hh
      obtain ⟨a, _, uniq⟩ := (lattice v).mpr hv
      exact (uniq u (ind ((fm u).symm.trans hh))).trans (uniq w rep).symm
  · intro q; rw [← normRange]; apply exists_congr; intro w; constructor
    · intro h; funext j; exact (normExps s x (fun _ => rfl) norm w j).symm.trans (h j)
    · intro h j; exact (normExps s x (fun _ => rfl) norm w j).trans (congrFun h j)


end MinusFiveSupport
