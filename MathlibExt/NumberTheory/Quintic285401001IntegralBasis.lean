/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# The quintic power basis of discriminant 285401001

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 2.
-/
namespace NumberField
open Polynomial Module IntermediateField
open scoped NumberField nonZeroDivisors
noncomputable section
private abbrev f (R : Type*) [CommRing R] : R[X] :=
  X ^ 5 + 17 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + X + 1

private lemma irr : Irreducible (f ℚ) := by
  let g := f (ZMod 2); have m : g.Monic := by dsimp [g, f]; monicity!
  have d : g.natDegree = 5 := by dsimp [g, f]; compute_degree!
  have i : Irreducible g := by
    apply (m.irreducible_iff_lt_natDegree_lt (fun h => by simp [h] at d)).mpr
    intro q mq h
    rw [Finset.mem_Ioc, d] at h
    have cases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
    rcases cases with e | e
    · intro hd
      have z :=
        aeval_eq_zero_of_dvd_aeval_eq_zero hd
          (show aeval (-q.coeff 0) q = 0 by
            nth_rw 2 [mq.eq_X_add_C e]
            simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_self_apply,
              neg_add_cancel])
      have impossible :
        ∀ u : ZMod 2, u ^ 5 + 17 * u ^ 4 + 3 * u ^ 3 + 2 * u ^ 2 + u + 1 ≠ 0 := by
        decide +kernel
      exact impossible _ (by simpa [g, f, map_ofNat] using z)
    · obtain ⟨a, b, eq⟩ := isMonicOfDegree_two_iff.mp ⟨e, mq⟩; intro hd
      let w : QuadraticAlgebra (ZMod 2) (-b) (-a) := QuadraticAlgebra.omega
      have zero : aeval w q = 0 := by
        rw [eq]
        simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
        change w ^ 2 + QuadraticAlgebra.C a * w + QuadraticAlgebra.C b = 0
        exact
          (by decide +kernel :
              ∀ a b : ZMod 2,
                let w : QuadraticAlgebra (ZMod 2) (-b) (-a) := QuadraticAlgebra.omega
                w ^ 2 + QuadraticAlgebra.C a * w + QuadraticAlgebra.C b = 0)
            a b
      have z := aeval_eq_zero_of_dvd_aeval_eq_zero hd zero
      exact
        (by decide +kernel :
            ∀ a b : ZMod 2,
              let w : QuadraticAlgebra (ZMod 2) (-b) (-a) := QuadraticAlgebra.omega
              w ^ 5 + 17 * w ^ 4 + 3 * w ^ 3 + 2 * w ^ 2 + w + 1 ≠ 0)
          a b
          (by
            simpa only [g, f, map_add, map_pow, map_one, map_mul, map_ofNat,
              aeval_X] using z)
  have mm : (f ℤ).Monic := by dsimp [f]; monicity!
  have h :=
    Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ mm
      (by simpa [f, map_ofNat] using i)
  simpa [f, map_ofNat] using
    (mm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h

private def cm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 = n then
      if i.val = 4 then -17 else if i.val = 3 then -3 else if i.val = 2 then -2 else -1
    else if i.val = j.val + 1 then 1 else 0

private lemma hankel (n : ℕ) (h : n = 5) :
    (Matrix.of fun i j : Fin n => Matrix.trace ((cm n) ^ (i.val + j.val))).det =
      285401001 :=
  by subst n; decide +kernel

private lemma sf : Squarefree (285401001 : ℤ) :=
  Int.squarefree_natAbs.mp (by decide +kernel)

private lemma denominator {K : Type*} [Field K] [CharZero K] (A : AddSubgroup K)
    [Free ℤ A.toIntSubmodule] [Module.Finite ℤ A.toIntSubmodule] (d : ℕ) (hd : d ≠ 0) :
    A.relIndex (A.comap (nsmulAddMonoidHom d)) = d ^ finrank ℤ A := by
  let g := nsmulAddMonoidHom (α := K) d
  have inj : Function.Injective g := fun a b h => by
    change d • a = d • b at h
    simpa [nsmul_eq_mul, hd] using h
  have sur : Function.Surjective g := fun a =>
    ⟨a / d, by change d • (a / d) = a; rw [nsmul_eq_mul]; field_simp⟩
  rw [← AddSubgroup.relIndex_map_map_of_injective A _ inj,
    AddSubgroup.map_comap_eq_self
      (show A ≤ g.range by rw [AddMonoidHom.range_eq_top.mpr sur]; exact le_top)]
  exact AddSubgroup.relIndex_map_nsmul d A

set_option maxHeartbeats 700000 in
-- Compare two trace matrices across the fraction-field and integral-algebra structures.

/-- **The quintic of discriminant 285401001 has an integral power basis.**
Let $K$ be a number field generated over $\mathbb Q$ by a root $\alpha$ of
$X^5+17X^4+3X^3+2X^2+X+1$. This polynomial is irreducible over $\mathbb Q$; $\mathbb Z[\alpha]$ is
the ring of integers of $K$, with $\mathbb Z$-basis $1,\alpha,\dots,\alpha^4$; the discriminant
of $K$ is $285401001$; and $\mathbb Z[\alpha]$ has index $285401001^5$ in
$285401001^{-1}\mathbb Z[\alpha]$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Chapter 2, pp. 41, 43. The mod-two irreducibility and trace-matrix certificates are
derived here. -/
public theorem quintic_285401001_integral_power_basis {K : Type*} [Field K]
    [NumberField K] (a : K) (gen : Algebra.adjoin ℚ { a } = ⊤)
    (h : a ^ 5 + 17 * a ^ 4 + 3 * a ^ 3 + 2 * a ^ 2 + a + 1 = 0) :
    Irreducible (X ^ 5 + 17 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + X + 1 : ℚ[X]) ∧
      ∃ z : 𝓞 K,
        (z : K) = a ∧
          Algebra.adjoin ℤ { z } = ⊤ ∧
            discr K = 285401001 ∧
              (∃ B : Basis (Fin 5) ℤ (𝓞 K), ∀ i, B i = z ^ i.val) ∧
                let A := (Algebra.adjoin ℤ { a }).toSubmodule.toAddSubgroup
                A.relIndex (A.comap (nsmulAddMonoidHom 285401001)) = 285401001 ^ 5 := by
  classical
  have ma : (f ℚ).Monic := by dsimp [f]; monicity!
  have ev : aeval a (f ℚ) = 0 := by simpa [f, map_ofNat] using h
  have zi : IsIntegral ℤ a :=
    ⟨f ℤ, by dsimp [f]; monicity!, by simpa [f, map_ofNat] using h⟩
  let z : 𝓞 K := ⟨a, zi⟩
  let pb := PowerBasis.ofAdjoinEqTop' (show IsIntegral ℚ a from ⟨f ℚ, ma, ev⟩) gen
  have bg : pb.gen = a := by simp [pb]
  have mp : minpoly ℚ pb.gen = f ℚ :=
    bg ▸ (minpoly.eq_of_irreducible_of_monic irr ev ma).symm
  have dim : pb.dim = 5 := by rw [← pb.natDegree_minpoly, mp]; dsimp [f]; compute_degree!
  have mat :
    Algebra.leftMulMatrix pb.basis pb.gen = (cm pb.dim).map (Int.castRingHom ℚ) := by
    rw [pb.leftMulMatrix, pb.minpolyGen_eq, mp]; ext i j
    simp only [cm, Matrix.of_apply, Matrix.map_apply, f, coeff_add, coeff_X_pow,
      coeff_ofNat_mul, coeff_X, coeff_one]
    have hi := i.isLt; split_ifs <;> simp_all; omega
  let v (i : Fin pb.dim) : 𝓞 K := z ^ i.val
  have dis : Algebra.discr ℤ v = 285401001 := by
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
  have df : discr K = 285401001 := by
    have hk := discr_eq_discr K B
    rw [show ⇑B = v from funext vals, dis] at hk; exact hk.symm
  let C : Basis (Fin 5) ℤ (𝓞 K) := B.reindex (finCongr dim)
  have cv (i : Fin 5) : C i = z ^ i.val := by
    dsimp only [C]
    rw [Basis.reindex_apply, vals]; rfl
  refine ⟨irr, z, rfl, top, df, ⟨C, cv⟩, ?_⟩
  let A := Algebra.adjoin ℤ { a }; let pbZ := Algebra.adjoin.powerBasis' zi
  have mpZ : (minpoly ℤ a).natDegree = 5 := by
    rw [← (minpoly.monic zi).natDegree_map (algebraMap ℤ ℚ), ←
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ zi, ← bg, pb.natDegree_minpoly,
      dim]
  have dg : finrank ℤ A = 5 := by
    rw [pbZ.finrank]; change (minpoly ℤ a).natDegree = 5
    have qq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ zi
    rw [show minpoly ℚ a = f ℚ from bg ▸ mp] at qq
    have md := congrArg natDegree qq; rw [(minpoly.monic zi).natDegree_map] at md
    exact md.symm.trans (by dsimp [f]; compute_degree!)
  let free : Module.Free ℤ A := Module.Free.of_basis pbZ.basis
  let finite : Module.Finite ℤ A := pbZ.finite
  let S := A.toSubmodule.toAddSubgroup
  let ee : A ≃ₗ[ℤ] S.toIntSubmodule :=
    AddEquiv.toIntLinearEquiv
      (show A ≃+ S.toIntSubmodule from
        { toFun := fun z => ⟨z.val, z.prop⟩, invFun := fun z => ⟨z.val, z.prop⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl })
  let freeS : Module.Free ℤ S.toIntSubmodule := Module.Free.of_basis (pbZ.basis.map ee)
  let finiteS : Module.Finite ℤ S.toIntSubmodule :=
    Module.Finite.of_basis (pbZ.basis.map ee)
  exact
    (denominator S 285401001 (by decide)).trans
      (by rw [show finrank ℤ S = 5 from ee.finrank_eq.symm.trans dg])


end
end NumberField
