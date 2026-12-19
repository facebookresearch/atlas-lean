/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The integral power basis of the totally real quintic of discriminant 38569

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 2.
* J. S. Milne, *Fields and Galois Theory*, Chapter 4.
-/

open Polynomial Module Ideal NumberField
open scoped NumberField
namespace NumberField
open scoped nonZeroDivisors

private lemma residueOrder {F : ℤ[X]} (hm : F.Monic)
    (sep : (F.map (Int.castRingHom ℚ)).Separable) (p : ℕ) [Fact p.Prime] :
    ∃ σ : (F.map (Int.castRingHom ℚ)).Gal,
      ∀ g : (ZMod p)[X],
        Irreducible g → g ∣ F.map (Int.castRingHom (ZMod p)) → g.natDegree ∣ orderOf σ := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let _quintic38569SplittingField : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _quintic38569Galois : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let _quintic38569Prime := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let _quintic38569Maximal := mQ; let _quintic38569Lies := lies
  let _quintic38569PrimeAbove := mQ.isPrime
  let _quintic38569UpperField := Ideal.Quotient.field Q
  let _quintic38569LowerField := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  have equiv := Int.quotientSpanNatEquivZMod p
  let _quintic38569LowerFinite := Fintype.ofEquiv (ZMod p) equiv.symm.toEquiv
  have cardB : Fintype.card B = p := by rw [Fintype.card_congr equiv.toEquiv, ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P, Ideal.map_span, NeZero.ne p] at hp
  let _quintic38569UpperFinite := Fintype.ofFinite T
  let _quintic38569FractionAction := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  refine ⟨a.val, ?_⟩
  let z : ZMod p →+* T := (algebraMap B T).comp equiv.symm.toRingHom
  let _quintic38569ResidueAlgebra : Algebra (ZMod p) T := z.toAlgebra
  have spL : ((F.map (algebraMap ℤ (𝓞 L))).map (algebraMap (𝓞 L) L)).Splits := by
    convert SplittingField.splits f using 1
    simp only [f, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; congr 1
  have spO :=
    spL.of_splits_algebraMap
      (by
        intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩
        have H := aeval_eq_zero_of_mem_rootSet hx
        simp only [aeval_def, eval₂_map] at H ⊢
        convert H using 2; exact Subsingleton.elim _ _)
  have red : ((F.map (Int.castRingHom (ZMod p))).map z).Splits := by
    convert spO.map (Ideal.Quotient.mk Q) using 1; simp only [Polynomial.map_map]; congr 1
    exact Subsingleton.elim _ _
  intro g irr dvd
  have sp := red.of_dvd (map_ne_zero (hm.map _).ne_zero) (map_dvd z dvd)
  have d := irr.natDegree_dvd_finrank (L := T) sp
  have Bdim : finrank (ZMod p) T = finrank B T := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    calc
      p ^ finrank (ZMod p) T = Fintype.card T := by
        simpa using (Module.card_eq_pow_finrank (K := ZMod p) (V := T)).symm
      _ = p ^ finrank B T := by
        simpa only [cardB] using (Module.card_eq_pow_finrank (K := B) (V := T))
  have r := orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) a
  rw [ha, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at r
  exact (Bdim ▸ d).trans (r.trans (dvd_of_eq (Subgroup.orderOf_coe a).symm))

private noncomputable abbrev five (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 - 5 * X ^ 3 + 4 * X - 1

private lemma fiveMonic : (five ℤ).Monic := by dsimp [five]; monicity!

private lemma fiveSmall : Irreducible (five (ZMod 2)) := by
  let g := five (ZMod 2)
  have deg : g.natDegree = 5 := by dsimp [g, five]; compute_degree!
  have nz : g ≠ 0 := fun h => by simp [h] at deg
  have bez : IsCoprime g (X ^ 4 - X) := by
    use 1 + X + X ^ 3, 1 + X ^ 4
    change
      (1 + X + X ^ 3) * (X ^ 5 - 5 * X ^ 3 + 4 * X - 1) + (1 + X ^ 4) * (X ^ 4 - X) = 1
    have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination (X ^ 8 - 2 * X ^ 6 - 3 * X ^ 3 + 2 * X ^ 2 + X - 1) * ch
  apply
    (irreducible_iff_lt_natDegree_lt nz (g.not_isUnit_of_natDegree_pos (by omega))).mpr
  intro q mq dq dv; rw [Finset.mem_Ioc, deg] at dq
  obtain ⟨v, irr, div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (q.not_isUnit_of_natDegree_pos dq.1) mq.ne_zero
  have low := natDegree_le_of_dvd div mq.ne_zero
  have pos := Irreducible.natDegree_pos irr
  have ub : v.natDegree ≤ 2 := by omega
  have d : v.natDegree ∣ 2 := by interval_cases h : v.natDegree <;> decide
  have dvd := (irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 2)).mp d
  exact
    irr.not_isUnit
      (bez.isUnit_of_dvd' (div.trans dv) (by simpa [Nat.card_eq_fintype_card] using dvd))

private lemma realCount : Fintype.card ((five ℚ).rootSet ℝ) = 5 := by
  classical
  let f := five ℚ
  have dg : f.natDegree = 5 := by dsimp [f, five]; compute_degree!
  have nz : f ≠ 0 := by intro h; simp [h] at dg
  let g := fun x : ℝ => x ^ 5 - 5 * x ^ 3 + 4 * x - 1
  have ev (x : ℝ) : aeval x f = g x := by simp [f, five, g, map_ofNat]
  have c : Continuous g := by fun_prop (disch := positivity)
  have iv {a b : ℝ} (ab : a < b) (sg : g a < 0 ∧ 0 < g b ∨ g b < 0 ∧ 0 < g a) :
    ∃ x, a < x ∧ x < b ∧ x ∈ f.rootSet ℝ := by
    rcases sg with ⟨neg, pos⟩ | ⟨neg, pos⟩
    · obtain ⟨x, hx, z⟩ :=
        intermediate_value_Icc ab.le c.continuousOn (Set.mem_Icc.mpr ⟨neg.le, pos.le⟩)
      exact
        ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
          lt_of_le_of_ne hx.2 (by rintro rfl; linarith),
          (mem_rootSet_of_ne nz).mpr ((ev x).trans z)⟩
    · obtain ⟨x, hx, z⟩ :=
        intermediate_value_Icc' ab.le c.continuousOn (Set.mem_Icc.mpr ⟨neg.le, pos.le⟩)
      exact
        ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
          lt_of_le_of_ne hx.2 (by rintro rfl; linarith),
          (mem_rootSet_of_ne nz).mpr ((ev x).trans z)⟩
  obtain ⟨a, al, au, ar⟩ := iv (a := -2) (b := -5 / 3) (by norm_num) (by norm_num [g])
  obtain ⟨b, bl, bu, br⟩ := iv (a := -4 / 3) (b := -1) (by norm_num) (by norm_num [g])
  obtain ⟨c, cl, cu, cr⟩ := iv (a := 0) (b := 1 / 3) (by norm_num) (by norm_num [g])
  obtain ⟨d, dl, du, dr⟩ := iv (a := 2 / 3) (b := 1) (by norm_num) (by norm_num [g])
  obtain ⟨e, el, eu, er⟩ := iv (a := 2) (b := 7 / 3) (by norm_num) (by norm_num [g])
  have emb : Fin 5 ↪ f.rootSet ℝ :=
    ⟨![⟨a, ar⟩, ⟨b, br⟩, ⟨c, cr⟩, ⟨d, dr⟩, ⟨e, er⟩], by
      intro i j h
      apply_fun Subtype.val at h; fin_cases i <;> fin_cases j <;> simp_all <;> linarith⟩
  apply le_antisymm
  · trans f.natDegree
    · exact
        (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)).le.trans
          (f.ncard_rootSet_le ℝ)
    · dsimp [f, five]; compute_degree!
  · simpa using Fintype.card_le_of_embedding emb

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
-- The larger heartbeat budget is for this finite permutation certificate alone.

private lemma swapCertificate :
      ∀ σ : Equiv.Perm (Fin 5),
        σ ^ 20 ≠ 1 → σ ^ 15 ≠ 1 → ∃ i j, i ≠ j ∧ σ ^ 3 = Equiv.swap i j :=
    by decide +kernel

private lemma quinticAction :
    let f := (X ^ 5 - 5 * X ^ 3 + 4 * X - 1 : ℚ[X])
    letI _quintic38569Split : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
      ⟨SplittingField.splits f⟩
    Fintype.card (f.rootSet ℝ) = 5 ∧
      Irreducible f ∧ Function.Surjective (Gal.galActionHom f f.SplittingField) := by
  classical
  intro f
  let fs : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have mi : Irreducible (five ℤ) :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ fiveMonic
      (by simpa [five] using fiveSmall)
  have irr : Irreducible f := by
    simpa [f, five] using
      (fiveMonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp mi
  refine ⟨realCount, irr, ?_⟩
  let a := Gal.galActionHom f f.SplittingField
  have dg : f.natDegree = 5 := by dsimp [f]; compute_degree!
  let e :=
    Fintype.equivFinOfCardEq
      ((card_rootSet_eq_natDegree irr.separable (SplittingField.splits f)).trans dg)
  let b := e.permCongrHom.toMonoidHom.comp a
  have inj : Function.Injective b :=
    e.permCongrHom.injective.comp (Gal.galActionHom_injective f f.SplittingField)
  have d5 := Gal.prime_degree_dvd_card irr (dg ▸ Nat.prime_five)
  have d : 5 ∣ Fintype.card b.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    simpa only [show f.natDegree = 5 by dsimp [f]; compute_degree!] using d5
  let _quintic38569PrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
  have ir2 : Irreducible (X ^ 2 + 17 * X + 7 : (ZMod 19)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 2 + 17 * X + 7 : (ZMod 19)[X]).natDegree = 2 by
      compute_degree!]
      decide
    · intro x; simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
      revert x; decide +kernel
  have ir3 : Irreducible (X ^ 3 + 2 * X ^ 2 + 11 * X + 8 : (ZMod 19)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 3 + 2 * X ^ 2 + 11 * X + 8 : (ZMod 19)[X]).natDegree = 3 by
          compute_degree!]
      decide
    · intro x; simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
      revert x; decide +kernel
  let q := (X ^ 2 + 17 * X + 7 : (ZMod 19)[X])
  let c := (X ^ 3 + 2 * X ^ 2 + 11 * X + 8 : (ZMod 19)[X])
  have fac : (five ℤ).map (Int.castRingHom (ZMod 19)) = q * c := by
    simp [five, q, c]
    have ch : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
    linear_combination -(X ^ 4 + 3 * X ^ 3 + 11 * X ^ 2 + 11 * X + 3) * ch
  have sep : ((five ℤ).map (Int.castRingHom ℚ)).Separable := by
    simpa [f, five] using irr.separable
  obtain ⟨σ, h⟩ := residueOrder fiveMonic sep 19
  have h₂ := h q ir2 (by rw [fac]; exact dvd_mul_right ..)
  have h₃ := h c ir3 (by rw [fac]; exact dvd_mul_left ..)
  rw [show q.natDegree = 2 by dsimp [q]; compute_degree!] at h₂
  rw [show c.natDegree = 3 by dsimp [c]; compute_degree!] at h₃
  have idf : (five ℤ).map (Int.castRingHom ℚ) = f := by simp [f, five]
  revert σ; rw [idf]; intro σ _ h₂ h₃
  let τ := b σ
  rw [← orderOf_injective b inj σ] at h₂ h₃
  have h20 : τ ^ 20 ≠ 1 := fun hp =>
    (by decide : ¬3 ∣ 20) (h₃.trans (orderOf_dvd_iff_pow_eq_one.mpr hp))
  have h15 : τ ^ 15 ≠ 1 := fun hp =>
    (by decide : ¬2 ∣ 15) (h₂.trans (orderOf_dvd_iff_pow_eq_one.mpr hp))
  obtain ⟨i, j, ij, hij⟩ := swapCertificate τ h20 h15
  have top :=
    Equiv.Perm.subgroup_eq_top_of_swap_mem (H := b.range) (by decide) (by simpa using d)
      (τ := τ ^ 3) ⟨σ ^ 3, map_pow ..⟩ ⟨i, j, ij, hij⟩
  have onto := MonoidHom.range_eq_top.mp top
  exact fun y => by
    obtain ⟨v, hv⟩ := onto (e.permCongrHom y)
    exact ⟨v, e.permCongrHom.injective hv⟩

private def cm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 = n then
      if i.val = 0 then 1 else if i.val = 1 then -4 else if i.val = 3 then 5 else 0
    else if i.val = j.val + 1 then 1 else 0

private lemma hankel (n : ℕ) (h : n = 5) :
    (Matrix.of fun i j : Fin n => Matrix.trace ((cm n) ^ (i.val + j.val))).det = 38569 :=
  by subst n; decide +kernel

private lemma sf : Squarefree (38569 : ℤ) :=
  Int.squarefree_natAbs.mp (by decide +kernel)

set_option maxHeartbeats 700000 in
-- Compare the integral trace form with the powers of the rational companion matrix.

/-- **An integral power basis in the totally real quintic of discriminant 38569.**
Let $\alpha$ be a root of $X^5-5X^3+4X-1$. Then $1,\alpha,\dots,\alpha^4$ form a basis of the full
ring of integers in its stem field. The trace form has determinant 38569, a prime, so the
power order has index one. The five roots are real and the Galois group of the quintic is $S_5$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, the worked quintic in “Using PARI,” p. 43. The Galois action is also treated in
[*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10,
Remark 4.18, p. 53, and the computation on p. 57. -/
public theorem totally_real_quintic_38569_integral_basis_and_symmetric_galois_group
    {K : Type*} [Field K] [NumberField K] (a : K) (gen : Algebra.adjoin ℚ { a } = ⊤)
    (h : a ^ 5 - 5 * a ^ 3 + 4 * a - 1 = 0) :
    let f := (X ^ 5 - 5 * X ^ 3 + 4 * X - 1 : ℚ[X])
    letI _quintic38569ActionSplit :
      Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
    Fintype.card (f.rootSet ℝ) = 5 ∧
      Irreducible f ∧
        Function.Surjective (Gal.galActionHom f f.SplittingField) ∧
          discr K = 38569 ∧
            ∃ z : 𝓞 K,
              (z : K) = a ∧
                Algebra.adjoin ℤ { z } = ⊤ ∧
                  ∃ B : Basis (Fin 5) ℤ (𝓞 K), ∀ i, B i = z ^ i.val := by
  classical
  intro f
  obtain ⟨real, irr, act⟩ := quinticAction
  have ma : (five ℚ).Monic := by dsimp [five]; monicity!
  have ev : aeval a (five ℚ) = 0 := by simpa [five, map_ofNat] using h
  have zi : IsIntegral ℤ a :=
    ⟨five ℤ, by dsimp [five]; monicity!, by simpa [five, map_ofNat] using h⟩
  let z : 𝓞 K := ⟨a, zi⟩
  let pb := PowerBasis.ofAdjoinEqTop' (show IsIntegral ℚ a from ⟨five ℚ, ma, ev⟩) gen
  have bg : pb.gen = a := by simp [pb]
  have mp : minpoly ℚ pb.gen = five ℚ :=
    bg ▸ (minpoly.eq_of_irreducible_of_monic irr ev ma).symm
  have dim : pb.dim = 5 := by
    rw [← pb.natDegree_minpoly, mp]; dsimp [five]
    compute_degree!
  have mat :
    Algebra.leftMulMatrix pb.basis pb.gen = (cm pb.dim).map (Int.castRingHom ℚ) := by
    rw [pb.leftMulMatrix, pb.minpolyGen_eq, mp]; ext i j
    simp only [cm, Matrix.of_apply, Matrix.map_apply, five, coeff_sub, coeff_add,
      coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]
    have hi : i.val < 5 := dim ▸ i.isLt
    clear * - hi
    split_ifs <;> norm_num <;> omega
  let v (i : Fin pb.dim) : 𝓞 K := z ^ i.val
  have dis : Algebra.discr ℤ v = 38569 := by
    rw [Algebra.discr_def]; convert hankel pb.dim dim using 2; ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    apply (Int.cast_injective (α := ℚ))
    change
      (algebraMap ℤ ℚ) (Algebra.trace ℤ (𝓞 K) (v i * v j)) =
        (Int.castRingHom ℚ) (Matrix.trace ((cm pb.dim) ^ (i.val + j.val)))
    rw [← Algebra.trace_localization ℤ ℤ⁰ (Sₘ := K) (Rₘ := ℚ),
      Algebra.trace_eq_matrix_trace pb.basis, AddMonoidHom.map_trace]
    rw [show (algebraMap (𝓞 K) K) (v i * v j) = pb.gen ^ (i.val + j.val) by
        change a ^ i.val * a ^ j.val = _; rw [bg, pow_add],
      map_pow, mat]
    exact
      congrArg Matrix.trace
        ((map_pow ((Int.castRingHom ℚ).mapMatrix) (cm pb.dim) (i.val + j.val)).symm)
  have rank : finrank ℤ (𝓞 K) = pb.dim := (RingOfIntegers.rank K).trans pb.finrank
  let b := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr rank)
  let M := b.toMatrix v
  have disc := Algebra.discr_of_matrix_vecMul b M
  rw [Basis.toMatrix_map_vecMul, dis, discr_eq_discr K b] at disc
  have unit : IsUnit M.det := sf M.det ⟨discr K, by simpa only [pow_two] using disc⟩
  let t := b.constr ℤ v
  have matEq : LinearMap.toMatrix b b t = M := by
    ext i j
    simp [t, M, Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have detU : IsUnit (LinearMap.toMatrix b b t).det := matEq.symm ▸ unit
  let e := LinearEquiv.ofIsUnitDet detU
  let B := b.map e
  have vals (i : Fin pb.dim) : B i = v i := by change t (b i) = _; simp [t]
  have top : Algebra.adjoin ℤ { z } = ⊤ := by
    apply Algebra.eq_top_iff.mpr; intro x; rw [← B.sum_repr x]; apply Subalgebra.sum_mem
    intro i _; apply Subalgebra.smul_mem; rw [vals]
    exact (Algebra.adjoin ℤ { z }).pow_mem (Algebra.self_mem_adjoin_singleton ℤ z) i.val
  have df : discr K = 38569 := by
    have hk := discr_eq_discr K B
    rw [show ⇑B = v from funext vals, dis] at hk; exact hk.symm
  let C : Basis (Fin 5) ℤ (𝓞 K) := B.reindex (finCongr dim)
  have cv (i : Fin 5) : C i = z ^ i.val := by
    dsimp only [C]
    rw [Basis.reindex_apply, vals]; rfl
  exact ⟨real, irr, act, df, z, rfl, top, C, cv⟩


end NumberField
