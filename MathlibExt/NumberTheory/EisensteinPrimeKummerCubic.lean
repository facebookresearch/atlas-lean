/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Eisenstein.DiscreteValuationRingRoot
public import MathlibExt.RingTheory.LocalRing.ResidueField.AdjoinRootLift
public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.NumberTheory.Padics.PthPowerUnits
import MathlibExt.NumberTheory.RamificationInertia.ResidueGenerator
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# Three Kummer cubic algebras at the Eisenstein prime

## References

* J. S. Milne, *Class Field Theory*, VII, Appendix A, Remark A.6.
-/

namespace Padic
open Polynomial IsLocalRing Module AdjoinRoot
open scoped Polynomial IntermediateField
private abbrev Z := ℤ_[3]
private noncomputable abbrev g : Z[X] := X ^ 2 + C 3 * X + C 3
private noncomputable abbrev R := AdjoinRoot g
private lemma gd : g.IsMonicOfDegree 2 := isMonicOfDegree_add_add_two ..
private lemma es : g.IsEisensteinAt (maximalIdeal Z) := by
  have ir : Irreducible (3 : Z) := PadicInt.irreducible_p
  have mi : maximalIdeal Z = Ideal.span {(3 : Z)} := ir.maximalIdeal_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [gd.monic.leadingCoeff]; exact notMem_maximalIdeal.mpr isUnit_one
  · intro i hi; rw [gd.natDegree_eq] at hi; interval_cases i <;> simp [g, mi, coeff_X_pow]
  · rw [mi, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [g, coeff_add, coeff_X_pow, coeff_mul_X_zero, add_zero, coeff_C_zero]
    intro h
    obtain ⟨u, hu⟩ := h; apply ir.not_isUnit; apply isUnit_iff_exists_inv.mpr; use u
    apply mul_left_cancel₀ ir.ne_zero; norm_num at hu; linear_combination -hu
private instance primeEisensteinBaseDomain : IsDomain R := AdjoinRoot.isDomain_of_prime
  ((es.irreducible (maximalIdeal.isMaximal Z).isPrime gd.monic.isPrimitive
    (by rw [gd.natDegree_eq]; decide)).prime)
private noncomputable instance primeEisensteinBaseDVR : IsDiscreteValuationRing R :=
  AdjoinRoot.isDiscreteValuationRing_of_isEisensteinAt g es gd.monic
    (by rw [gd.natDegree_eq]; decide)
private noncomputable abbrev t : R := root g
private noncomputable abbrev ζ : R := 1 + t
private lemma tIrr : Irreducible t := AdjoinRoot.irreducible_root_of_isEisensteinAt g es gd.monic
    (by rw [gd.natDegree_eq]; decide)
private lemma tEq : t ^ 2 + 3 * t + 3 = 0 := by
  have h := eval₂_root g; simpa [g, t, map_ofNat] using h
private lemma zEq : ζ ^ 2 + ζ + 1 = 0 := by dsimp only [ζ]; linear_combination tEq
private lemma zCube : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * zEq
private lemma rfin : finrank Z R = 2 := (powerBasis' gd.monic).finrank.trans
    ((powerBasis'_dim gd.monic).trans gd.natDegree_eq)
private lemma rfaith : FaithfulSMul Z R := (faithfulSMul_iff_algebraMap_injective ..).mpr
  (AdjoinRoot.of.injective_of_degree_ne_zero (by
    rw [degree_eq_natDegree gd.monic.ne_zero, gd.natDegree_eq]; decide))
private lemma residueBase : Nonempty (ResidueField R ≃+* ZMod 3) := by
  let := rfaith; let := gd.monic.finite_adjoinRoot; let := Algebra.IsIntegral.of_finite Z R
  let := Algebra.IsIntegral.isLocalHom Z R
  have gen : Algebra.adjoin Z {t} = ⊤ := adjoinRoot_eq_top
  have d := Ideal.inertiaDeg_eq_one_of_adjoin_singleton_eq_top (A := Z) (maximalIdeal R) t
    ((mem_maximalIdeal _).mpr tIrr.not_isUnit) gen
  have dd : finrank (ResidueField Z) (ResidueField R) = 1 := by
    rwa [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal Z) (maximalIdeal R)] at d
  let e := RingEquiv.ofBijective (algebraMap (ResidueField Z) (ResidueField R))
    (Module.Free.bijective_algebraMap_of_finrank_eq_one dd)
  exact ⟨e.symm.trans PadicInt.residueField⟩
private noncomputable abbrev cubic {A : Type*} [CommRing A] (a b c : A) : A[X] :=
    X ^ 3 + C a * X ^ 2 + C b * X + C c
private lemma cubicmd {A : Type*} [CommRing A] [Nontrivial A] (a b c : A) :
    (cubic a b c).IsMonicOfDegree 3 := by
  dsimp only [cubic]; apply IsMonicOfDegree.add_right _ (by compute_degree!)
  apply IsMonicOfDegree.add_right _ (by compute_degree!)
  exact (isMonicOfDegree_X_pow A 3).add_right (by compute_degree!)
private noncomputable abbrev unPoly := cubic (-t * ζ ^ 2) (-ζ ^ 2) (-1)
private noncomputable abbrev ramPoly := cubic (-t) (t ^ 2) (t * ζ)
private lemma ramE : ramPoly.IsEisensteinAt (maximalIdeal R) := by
  have u : IsUnit ζ := isUnit_iff_exists_inv.mpr ⟨ζ ^ 2, by linear_combination zCube⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [(cubicmd ..).monic.leadingCoeff]; exact notMem_maximalIdeal.mpr isUnit_one
  · intro i hi; rw [(cubicmd ..).natDegree_eq] at hi
    interval_cases i <;>
      simp only [ramPoly, cubic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C] <;> norm_num <;> simp [tIrr.not_isUnit]
  · have c0 : ramPoly.coeff 0 = t * ζ := by
      simp only [ramPoly, cubic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [c0, tIrr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro d; apply tIrr.not_isUnit; apply isUnit_of_dvd_unit _ u
    apply (mul_dvd_mul_iff_left tIrr.ne_zero).mp; simpa [pow_two] using d
private lemma unIrr : Irreducible (unPoly.map (residue R)) := by
  let e := residueBase.some
  have tv : residue R t = 0 := (residue_eq_zero_iff _).mpr
    ((mem_maximalIdeal _).mpr tIrr.not_isUnit)
  have red : unPoly.map (residue R) = cubic (0 : ResidueField R) (-1) (-1) := by
    simp [unPoly, cubic, ζ, tv]
  rw [red]; apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(cubicmd ..).natDegree_eq]; decide
  · intro x hx; have H := congrArg e hx.eq_zero
    have odd : ∀ y : ZMod 3, y ^ 3 - y - 1 ≠ 0 := by decide +kernel
    apply odd (e x); simp [cubic] at H
private lemma cubeTen : ∃ u : ℚ_[3], u ^ 3 = 10 := by
  have un : IsUnit (10 : Z) := PadicInt.isUnit_iff.mpr ((PadicInt.norm_natCast_eq_one_iff (p := 3)
    (n := 10)).mpr (by decide))
  obtain ⟨u, hu⟩ := (PadicInt.exists_pow_eq_iff_exists_sq_dvd_sub_pow
    (by decide : 3 ≠ 2) un.unit).mpr (by use 4, -6; rw [IsUnit.unit_spec]; norm_num)
  refine ⟨u, ?_⟩; rw [hu, IsUnit.unit_spec]; norm_cast
private lemma splitThree {K : Type*} [Field K] [CharZero K] (x z : K) (hx : x ^ 3 = 10)
    (hz : IsPrimitiveRoot z 3) : Nonempty (AdjoinRoot (X ^ 3 - C (10 : K)) ≃ₐ[K] (Fin 3 → K)) := by
  classical
  let f : K[X] := X ^ 3 - C 10
  let nodes (i : Fin 3) := x * z ^ i.val
  have nz : x ≠ 0 := by rintro rfl; norm_num at hx
  have inj : Function.Injective nodes := fun i j e => Fin.ext (hz.pow_inj i.isLt j.isLt
    (mul_left_cancel₀ nz e))
  have root (i) : f.eval (nodes i) = 0 := by
    have pow : (z ^ i.val) ^ 3 = 1 := by
      rw [←pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    simp [nodes, f, mul_pow, hx, pow]
  have rh (i) : f.eval₂ (Algebra.ofId K K) (nodes i) = 0 := by simpa using root i
  let ev := AlgHom.pi (fun i => liftAlgHom f (Algebra.ofId K K) (nodes i) (rh i))
  have sur : Function.Surjective ev := fun y =>
    ⟨AdjoinRoot.mk f (Lagrange.interpolate Finset.univ nodes y), by
      funext i
      change (liftAlgHom f (Algebra.ofId K K) (nodes i) (rh i)) (AdjoinRoot.mk _ _) = _
      rw [liftAlgHom_mk]
      simpa using Lagrange.eval_interpolate_at_node y inj.injOn (Finset.mem_univ i)⟩
  let ff := monic_X_pow_sub_C (10 : K) (by decide : 3 ≠ 0); let := ff.finite_adjoinRoot
  have d : finrank K (AdjoinRoot f) = finrank K (Fin 3 → K) := by
    rw [(powerBasis' ff).finrank, powerBasis'_dim, natDegree_X_pow_sub_C, finrank_fin_fun]
  exact ⟨AlgEquiv.ofBijective ev ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    ev.toLinearMap) d).mpr sur, sur⟩⟩
private abbrev F := FractionRing R
private noncomputable abbrev fracMap : ℚ_[3] →+* F := by
  let := rfaith
  exact IsFractionRing.lift (FaithfulSMul.algebraMap_injective Z F)
private noncomputable abbrev T := algebraMap R F t
private noncomputable abbrev U := algebraMap R F ζ
private lemma tU : T = U - 1 := by simp [U, ζ, T]
private lemma tne : T ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr tIrr.ne_zero
private lemma uu : U ^ 3 = 1 := by simpa [U] using congrArg (algebraMap R F) zCube
private lemma rel : T ^ 2 + 3 * U = 0 := by
  have h := congrArg (algebraMap R F) tEq
  simp only [map_add, map_mul, map_ofNat, map_pow, map_zero] at h
  change T ^ 2 + 3 * T + 3 = 0 at h
  rw [tU] at h ⊢; linear_combination h
private lemma prim : IsPrimitiveRoot U 3 := by
  have no : U ≠ 1 := by intro e; exact tne (by rw [tU, e, sub_self])
  have d := orderOf_dvd_of_pow_eq_one uu
  rcases (Nat.dvd_prime Nat.prime_three).mp d with h|h
  · exact (no (orderOf_eq_one_iff.mp h)).elim
  · simpa only [h] using IsPrimitiveRoot.orderOf U
private lemma genericFiber {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (f : A[X]) (h : f.Monic) (irr : Irreducible f) (hd : 0 < f.natDegree)
    [IsDomain (AdjoinRoot f)] :
    let B := AdjoinRoot f
    let K := FractionRing A
    let L := FractionRing B
    ∃ (_ : Algebra K L) (_ : IsScalarTower A K L), finrank K L = f.natDegree ∧
      Nonempty (AdjoinRoot (f.map (algebraMap A K)) ≃ₐ[K] L) := by
  intro B K L
  have faith : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_eq_natDegree h.ne_zero]; exact_mod_cast hd.ne'))
  let fa := FractionRing.liftAlgebra A L
  let : Algebra K L := fa; have tower := FractionRing.isScalarTower_liftAlgebra A L
  have d : finrank K L = f.natDegree := by
    rw [IsFractionRing.finrank_eq A K B L]; exact (powerBasis' h).finrank.trans (powerBasis'_dim h)
  let := FiniteDimensional.of_finrank_pos (d ▸ hd : 0 < finrank K L)
  let p := f.map (algebraMap A K)
  have ir : Fact (Irreducible p) := ⟨(h.irreducible_iff_irreducible_map_fraction_map (K :=
    K)).mp irr⟩
  have rhs : aeval (algebraMap B L (root f)) p = 0 := by
    rw [show p = f.map (algebraMap A K) from rfl, aeval_map_algebraMap]
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, mk_self, map_zero]
  let φ := liftAlgHom p (Algebra.ofId K L) (algebraMap B L (root f)) (by simpa
    [aeval_def] using rhs)
  let : FiniteDimensional K (AdjoinRoot p) := (h.map _).finite_adjoinRoot
  have dim : finrank K (AdjoinRoot p) = finrank K L := by
    rw [(powerBasis' (h.map _)).finrank, powerBasis'_dim, h.natDegree_map, d]
  exact ⟨fa, tower, d, ⟨AlgEquiv.ofBijective φ ⟨φ.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    φ.toLinearMap) dim).mp φ.injective⟩⟩⟩
private lemma radicalEquiv (f : R[X]) (hf : f.Monic) (hd : f.natDegree = 3) (a : F)
    (y : AdjoinRoot (f.map (algebraMap R F))) (hy : y ^ 3 = algebraMap F _ a)
    (recover : root (f.map (algebraMap R F)) ∈ Algebra.adjoin F {y}) :
    Nonempty (AdjoinRoot (X ^ 3 - C a) ≃ₐ[F] AdjoinRoot (f.map (algebraMap R F))) := by
  let p : F[X] := X ^ 3 - C a; let B := AdjoinRoot (f.map (algebraMap R F))
  let φ := liftAlgHom p (Algebra.ofId F B) y (by
    simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy]; exact sub_self _)
  have sur : Function.Surjective φ := by
    apply (AlgHom.range_eq_top φ).mp
    rw [←AdjoinRoot.adjoinRoot_eq_top (f := f.map (algebraMap R F))]
    apply le_antisymm (by rw [AdjoinRoot.adjoinRoot_eq_top]; exact le_top)
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    apply (show Algebra.adjoin F {y} ≤ φ.range from Algebra.adjoin_le
      (Set.singleton_subset_iff.mpr ⟨root p, by simp [φ]⟩)) recover
  let mm := monic_X_pow_sub_C a (by decide : 3 ≠ 0)
  let := mm.finite_adjoinRoot
  let := (hf.map (algebraMap R F)).finite_adjoinRoot
  have dim : finrank F (AdjoinRoot p) = finrank F B := by
    rw [(powerBasis' mm).finrank, (powerBasis' (hf.map _)).finrank, powerBasis'_dim,
      powerBasis'_dim, natDegree_X_pow_sub_C, hf.natDegree_map, hd]
  exact ⟨AlgEquiv.ofBijective φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    φ.toLinearMap) dim).mpr sur, sur⟩⟩
private lemma cubicRoot (a b c : R) :
    let f := (cubic a b c).map (algebraMap R F)
    let x := root f; let j := AdjoinRoot.of f
    x ^ 3 + j (algebraMap R F a) * x ^ 2 + j (algebraMap R F b) * x + j (algebraMap R F c) = 0 := by
  let f := (cubic a b c).map (algebraMap R F)
  have e := eval₂_root f
  change f.eval₂ (AdjoinRoot.of f) (root f) = 0 at e
  conv at e => lhs; enter [3]; unfold f cubic
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval₂_add,
    eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] using e
private lemma unIso : Nonempty (AdjoinRoot (X ^ 3 - C (1 + (U - 1) ^ 3)) ≃ₐ[F] AdjoinRoot
    (unPoly.map (algebraMap R F))) := by
  let B := AdjoinRoot (unPoly.map (algebraMap R F))
  let j := AdjoinRoot.of (unPoly.map (algebraMap R F))
  let x := root (unPoly.map (algebraMap R F))
  let y := 1 + j T * x
  have h : x ^ 3 - j T * (j U) ^ 2 * x ^ 2 - (j U) ^ 2 * x - 1 = 0 := by
    have e := cubicRoot (-t * ζ ^ 2) (-ζ ^ 2) (-1)
    change x ^ 3 + j (algebraMap R F (-t * ζ ^ 2)) * x ^ 2 + j (algebraMap R F (-ζ ^ 2)) * x + j
      (algebraMap R F (-1)) = 0 at e
    simpa only [map_mul, map_pow, map_neg, map_one, T, U, sub_eq_add_neg, neg_mul] using e
  have h1 : (j T) ^ 2 + 3 * (j U) = 0 := by simpa [map_ofNat] using congrArg j rel
  have h2 : j U ^ 3 = 1 := by simpa using congrArg j uu
  apply radicalEquiv unPoly (cubicmd ..).monic (cubicmd ..).natDegree_eq _ y
  · dsimp only [y]; rw [←tU, map_add, map_one, map_pow]; change _ = 1 + j T ^ 3
    linear_combination (j T) ^ 3 * h + (j T * (j U) ^ 2 * x ^ 2 + (j U) ^ 2 * x) * (j T) * h1 -
      (3 * (j T) ^ 2 * x ^ 2 + 3 * j T * x) * h2
  · have yin := Algebra.self_mem_adjoin_singleton F y
    let S := Algebra.adjoin F {y}
    have v : x = j T⁻¹ * (y - 1) := by
      dsimp only [y]
      rw [add_sub_cancel_left, ←mul_assoc, ←map_mul, inv_mul_cancel₀ tne, map_one, one_mul]
    rw [show root (unPoly.map (algebraMap R F)) = x from rfl, v]
    exact S.mul_mem (S.algebraMap_mem _) (S.sub_mem yin S.one_mem)
private lemma ramIso : Nonempty (AdjoinRoot (X ^ 3 - C (2 : F)) ≃ₐ[F] AdjoinRoot (ramPoly.map
    (algebraMap R F))) := by
  let f := ramPoly.map (algebraMap R F); let B := AdjoinRoot f; let j := AdjoinRoot.of f
  have ir := ramE.irreducible (maximalIdeal.isMaximal R).isPrime (cubicmd ..).monic.isPrimitive
    (by rw [(cubicmd ..).natDegree_eq]; decide)
  let prime : Fact (Irreducible f) :=
    ⟨((cubicmd ..).monic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp ir⟩
  let x := root f
  have h : x ^ 3 - j T * x ^ 2 + j T ^ 2 * x + j T * j U = 0 := by
    have e := cubicRoot (-t) (t ^ 2) (t * ζ)
    change x ^ 3 + j (algebraMap R F (-t)) * x ^ 2 + j (algebraMap R F (t ^ 2)) * x + j
      (algebraMap R F (t * ζ)) = 0 at e
    simpa only [map_mul, map_pow, map_neg, T, U, sub_eq_add_neg, neg_mul] using e
  have h1 : j T ^ 2 + 3 * j U = 0 := by simpa [map_ofNat] using congrArg j rel
  have nt : j T ≠ 0 := (map_ne_zero_iff _ j.injective).mpr tne
  have nu : j U ≠ 0 := (map_ne_zero_iff _ j.injective).mpr (fun e => by
    have h := uu; rw [e] at h; norm_num at h)
  have nx : x ≠ 0 := by
    intro e; apply mul_ne_zero nt nu
    simpa only [e, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      zero_add, add_zero] using h
  let y := j T / x - 1
  have hy : y ^ 3 = 2 := by dsimp only [y]; field_simp [nx]; linear_combination -3 * h + j T * h1
  apply radicalEquiv ramPoly (cubicmd ..).monic (cubicmd ..).natDegree_eq _ y
    (by rw [map_ofNat]; exact hy)
  let S := Algebra.adjoin F {y}; have ym := Algebra.self_mem_adjoin_singleton F y
  have e : x = j (T / 3) * (y ^ 2 - y + 1) := by
    have e1 : x * (y + 1) = j T := by dsimp only [y]; field_simp; ring
    have yp : y + 1 ≠ 0 := by dsimp only [y]; rw [sub_add_cancel]; exact div_ne_zero nt nx
    apply mul_left_injective₀ yp
    change x * (y + 1) = _ * (y + 1)
    have three : (3 : B) ≠ 0 := by
      intro h3; rw [h3, zero_mul, add_zero] at h1; exact pow_ne_zero 2 nt h1
    have cub : (y ^ 2 - y + 1) * (y + 1) = 3 := by linear_combination hy
    rw [e1, map_div₀, map_ofNat, mul_assoc, cub, div_mul_cancel₀ _ three]
  rw [show root f = x from rfl, e]
  exact S.mul_mem (S.algebraMap_mem _) (S.add_mem (S.sub_mem (S.pow_mem ym _) ym) S.one_mem)
private lemma cubicModel (f : R[X]) (md : f.IsMonicOfDegree 3)
    (hir : Irreducible f) (e d : ℕ) (a : F)
    (ha : Nonempty (AdjoinRoot (X ^ 3 - C a) ≃ₐ[F] AdjoinRoot (f.map (algebraMap R F))))
    (ext : ∀ [IsDomain (AdjoinRoot f)], ∃ (_ : IsDiscreteValuationRing (AdjoinRoot f))
      (_ : IsLocalHom (algebraMap R (AdjoinRoot f))),
      finrank (ResidueField R) (ResidueField (AdjoinRoot f)) = d) (dpos : 0 < d) (de : e * d = 3) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : Algebra R B) (_ : Module.Finite R B) (_ : IsLocalHom (algebraMap R B))
      (_ : Algebra F (FractionRing B)) (_ : IsScalarTower R F (FractionRing B)), Nonempty
        (AdjoinRoot (X ^ 3 - C a) ≃ₐ[F] FractionRing B) ∧
      (maximalIdeal B).ramificationIdx R = e ∧ finrank (ResidueField R) (ResidueField B) = d := by
  let B := AdjoinRoot f; let E := FractionRing B
  let dom : IsDomain B := AdjoinRoot.isDomain_of_prime hir.prime
  obtain ⟨dvr, loc, hf⟩ := ext
  let fin : Module.Finite R B := md.monic.finite_adjoinRoot
  let faith : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_eq_natDegree md.monic.ne_zero, md.natDegree_eq]; decide))
  obtain ⟨alg, tower, dim, ⟨iso⟩⟩ := genericFiber f md.monic hir (by rw [md.natDegree_eq]; decide)
  have three : finrank F E = 3 := dim.trans md.natDegree_eq
  let finiteDim : FiniteDimensional F E := .of_finrank_pos (by rw [three]; decide)
  have ef := IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField (A := R)
    (B := B) (K := F) (L := E)
  change finrank F E = (maximalIdeal B).ramificationIdx R * finrank (ResidueField R)
    (ResidueField B) at ef
  rw [hf] at ef
  have idx : e * d = (maximalIdeal B).ramificationIdx R * d := de.trans (three.symm.trans ef)
  exact ⟨B, inferInstance, dom, dvr, inferInstance, fin, loc, alg, tower, ⟨ha.some.trans iso⟩,
    Nat.eq_of_mul_eq_mul_right dpos idx.symm, hf⟩
private lemma urExt (dom : IsDomain (AdjoinRoot unPoly)) :
    ∃ (_ : IsDiscreteValuationRing (AdjoinRoot unPoly)) (_ : IsLocalHom (algebraMap R
      (AdjoinRoot unPoly))),
      finrank (ResidueField R) (ResidueField (AdjoinRoot unPoly)) = 3 := by
  let lr := DVRResidue.adjoinRoot_isLocalRing_of_monic_of_irreducible_map (cubicmd ..).monic unIrr
  let dv := DVRResidue.adjoinRoot_isDiscreteValuationRing_of_monic_of_irreducible_map
    (cubicmd ..).monic unIrr
  let : IsLocalRing (AdjoinRoot unPoly) := lr
  let loc : IsLocalHom (algebraMap R (AdjoinRoot unPoly)) :=
    DVRResidue.adjoinRoot_isLocalHom_of_irreducible_map unIrr
  let eq := DVRResidue.residueFieldAlgEquivAdjoinRootOfMapEq (g := unPoly) _ unIrr rfl
  have mm := (cubicmd (-t * ζ ^ 2) (-ζ ^ 2) (-1)).monic.map (residue R)
  refine ⟨dv, loc, eq.toLinearEquiv.finrank_eq.trans ?_⟩
  rw [(powerBasis' mm).finrank, powerBasis'_dim, (cubicmd ..).monic.natDegree_map,
    (cubicmd ..).natDegree_eq]
private lemma trExt (dom : IsDomain (AdjoinRoot ramPoly)) :
    ∃ (_ : IsDiscreteValuationRing (AdjoinRoot ramPoly)) (_ : IsLocalHom (algebraMap R
      (AdjoinRoot ramPoly))),
      finrank (ResidueField R) (ResidueField (AdjoinRoot ramPoly)) = 1 := by
  have md := cubicmd (-t) (t ^ 2) (t * ζ); have deg : 0 < ramPoly.natDegree := by
    rw [md.natDegree_eq]; decide
  let dv := AdjoinRoot.isDiscreteValuationRing_of_isEisensteinAt ramPoly ramE md.monic deg
  let : IsDiscreteValuationRing (AdjoinRoot ramPoly) := dv
  let := md.monic.finite_adjoinRoot; let := Algebra.IsIntegral.of_finite R (AdjoinRoot ramPoly)
  let faith : FaithfulSMul R (AdjoinRoot ramPoly) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_eq_natDegree md.monic.ne_zero, md.natDegree_eq]; decide))
  let loc := Algebra.IsIntegral.isLocalHom R (AdjoinRoot ramPoly)
  have irr := AdjoinRoot.irreducible_root_of_isEisensteinAt ramPoly ramE md.monic deg
  have hd := Ideal.inertiaDeg_eq_one_of_adjoin_singleton_eq_top (A := R) (maximalIdeal
    (AdjoinRoot ramPoly)) _ ((mem_maximalIdeal _).mpr irr.not_isUnit) AdjoinRoot.adjoinRoot_eq_top
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R) (maximalIdeal (AdjoinRoot ramPoly))] at hd
  exact ⟨dv, loc, hd⟩

set_option maxHeartbeats 1000000 in
-- Elaborating the two towers of fraction and residue fields needs additional heartbeats.
/-- **Three explicit Kummer cubics at the Eisenstein prime have different splitting types.**
Over ℚ₃(ζ₃) the radicands 10, 1+(ζ₃−1)³ and 2 give, respectively, the split algebra, the
unramified cubic field and a totally ramified cubic field. The base integer ring is generated
by ζ₃−1, a uniformizer with Eisenstein polynomial X²+3X+3. The two field presentations give
finite DVR extensions with their actual ramification indices and residue degrees.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, VII, Appendix A, Remark A.6(a,b), p. 227. All three radicand choices and local
calculations are derived here; Milne states the general primary and hyperprimary criteria. -/
public theorem eisenstein_prime_kummer_cubic_trichotomy :
    let A := AdjoinRoot (X ^ 2 + C (3 : ℤ_[3]) * X + C 3)
    ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
    let K := FractionRing A
    let ζ₃ := algebraMap A K (1 + AdjoinRoot.root (X ^ 2 + C (3 : ℤ_[3]) * X + C 3))
    ∃ (_ : Algebra ℚ_[3] K) (_ : IsScalarTower ℤ_[3] ℚ_[3] K), finrank ℚ_[3] K = 2 ∧
      IsPrimitiveRoot ζ₃ 3 ∧
      IntermediateField.adjoin ℚ_[3] {ζ₃} = ⊤ ∧ Nonempty (ResidueField A ≃+* ZMod 3) ∧
      Nonempty (AdjoinRoot (X ^ 3 - C (10 : K)) ≃ₐ[K] (Fin 3 → K)) ∧
      ∀ c : Bool, let a := if c then (1 + (ζ₃ - 1) ^ 3) else (2 : K)
        ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
          (_ : Algebra A B) (_ : Module.Finite A B) (_ : IsLocalHom (algebraMap A B))
          (_ : Algebra K (FractionRing B)) (_ : IsScalarTower A K (FractionRing B)),
          Nonempty (AdjoinRoot (X ^ 3 - C a) ≃ₐ[K] FractionRing B) ∧
          (maximalIdeal B).ramificationIdx A = (if c then 1 else 3) ∧
          finrank (ResidueField A) (ResidueField B) = (if c then 3 else 1) := by
  intro A; refine ⟨primeEisensteinBaseDomain, primeEisensteinBaseDVR, ?_⟩; intro K z
  let faith := rfaith
  let fa : Algebra ℚ_[3] F := fracMap.toAlgebra
  let tower : IsScalarTower Z ℚ_[3] F := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective Z F) x).symm)
  have rank : finrank ℚ_[3] F = 2 := (IsFractionRing.finrank_eq Z ℚ_[3] R F).trans rfin
  let cc : CharZero F := ⟨fun m n e => Nat.cast_injective (R := ℚ_[3]) (fracMap.injective
    (by simpa only [map_natCast] using e))⟩
  have ad : ℚ_[3]⟮U⟯= ⊤ := by
    let E := ℚ_[3]⟮U⟯
    have gen : ∀ a : R, algebraMap R F a ∈ E := by
      intro a; obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
      rw [←AdjoinRoot.aeval_eq]; induction q using Polynomial.induction_on' with
      | add f g hf hg => simpa using E.add_mem hf hg
      | monomial n a =>
        rw [aeval_monomial, map_mul, map_pow, ←IsScalarTower.algebraMap_apply Z R F]
        rw [IsScalarTower.algebraMap_apply Z ℚ_[3] F]; apply E.mul_mem (E.algebraMap_mem _)
        have et : T ∈ E := by
          rw [tU]; exact E.sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[3] U) E.one_mem
        exact E.pow_mem et n
    apply top_unique; intro w _; obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R w
    exact E.div_mem (gen a) (gen b)
  obtain ⟨v, hv⟩ := cubeTen
  have hval : (fracMap v) ^ 3 = (10 : F) := by
    simpa only [map_pow, map_ofNat] using congrArg fracMap hv
  refine ⟨fa, tower, rank, prim, ad, residueBase, splitThree _ _ hval prim, ?_⟩
  intro c; cases c
  · exact cubicModel ramPoly (cubicmd ..) (ramE.irreducible (maximalIdeal.isMaximal R).isPrime
    (cubicmd ..).monic.isPrimitive (by rw [(cubicmd ..).natDegree_eq]; decide)) 3 1 2 ramIso (by
      intro dom; exact trExt dom) (by decide) (by decide)
  · exact cubicModel unPoly (cubicmd ..) (Monic.irreducible_of_irreducible_map _ _
    (cubicmd ..).monic unIrr) 1 3 _ unIso (by intro dom; exact urExt dom) (by decide) (by decide)
end Padic
