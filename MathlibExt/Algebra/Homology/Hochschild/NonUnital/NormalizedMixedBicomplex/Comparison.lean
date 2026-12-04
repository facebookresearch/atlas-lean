/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.Hochschild.Normalized
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.MixedBicomplex

/-!
# Normalized Connes boundary and mixed bicomplex

For a commutative ring `k` and a unital ring `A` with compatible
central ground action, let `Ā=A/(k·1)` be the ground-module quotient.
The normalized regular chain level is `C̄_n=A ⊗[k] Ā^⊗n`, and
projection `p_n` keeps the coefficient while quotienting each tail
factor. The composite `p_(n+1)B_n` annihilates unit degeneracies and
therefore defines `B̄_n : C̄_n → C̄_(n+1)`.

On representatives, `B̄` is computed from unit insertion after the
full-word norm. Its cyclic sum has sign `(-1)^(nj)` and forward
cyclic order in the quotient tail. In low degrees,
`B̄₀(a)=1 ⊗ ā` and
`B̄₁(a ⊗ b̄)=1 ⊗ [ā,b̄]-1 ⊗ [b̄,ā]`.
The equations `B̄²=0` and `b̄B̄+B̄b̄=0` give the normalized mixed
complex and its first-quadrant bicomplex. The total normalization
projection is a quasi-isomorphism and gives the cyclic homology
comparison. Carrier lifts and naturality are completed in `NormalizedMixedBicomplex`.

## References

* J.-L. Loday, *Cyclic Homology*, second edition, 2.1.9–2.1.11, for normalization and the
  Connes mixed complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory Category Limits CategoryTheory.Preadditive AlgebraicTopology
open scoped TensorProduct BigOperators

universe u v w z t s

namespace ModuleCat.Algebra.Hochschild.NonUnital

section GroundQuotient

variable (k : Type u) (A : Type v) [CommRing k] [AddCommGroup A] [Module k A] [One A]

/-- Let `k` be a commutative ring and `A` a `k`-module with
distinguished element `1`. Put `Ā=A/(k·1)`, `q : A → Ā`,
`C_n=A ⊗[k] A^⊗n`, and `C̄_n=A ⊗[k] Ā^⊗n`.
Let `p_n=id_A ⊗ q^⊗n`, `s_n` insert `1` as the coefficient
and move all prior factors to the tail, and `N_n` be the signed
cyclic norm on the full `n+1` factors. For `x : C_n`, projection after insertion is
`p_(n+1)(s_n(x))=1 ⊗ q^⊗(n+1)(consEquiv(x))`. -/
theorem normalizationLevelMap_consInsert (n : ℕ) (x : A ⊗[k] TensorPower k n A) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n x) =
      1 ⊗ₜ[k] TensorPower.quotientMap
        (ModuleCat.Algebra.Hochschild.unitSubmodule k A) (n + 1)
        (TensorPower.consEquiv k A n x) := by
  let L : A ⊗[k] TensorPower k n A →ₗ[k]
      A ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A) :=
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom.comp
      (TensorPower.consInsert k A 1 n)
  let R : A ⊗[k] TensorPower k n A →ₗ[k]
      A ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A) :=
    (TensorProduct.mk k A
      (TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A)) 1).comp
        ((TensorPower.quotientMap
          (ModuleCat.Algebra.Hochschild.unitSubmodule k A) (n + 1)).comp
            (TensorPower.consEquiv k A n).toLinearMap)
  have h : L = R := by
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m a
    change (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
      1 ⊗ₜ[k] TensorPower.quotientMap
        (ModuleCat.Algebra.Hochschild.unitSubmodule k A) (n + 1)
        (TensorPower.consEquiv k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a))
    rw [TensorPower.consInsert_tmul, ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod,
      TensorPower.consEquiv_tmul, TensorPower.quotientMap_tprod]
  exact DFunLike.congr_fun h x

/-- Let `k` be a commutative ring and `A` a `k`-module with
distinguished element `1`. Put `Ā=A/(k·1)`, `q : A → Ā`,
`C_n=A ⊗[k] A^⊗n`, and `C̄_n=A ⊗[k] Ā^⊗n`.
Let `p_n=id_A ⊗ q^⊗n`, `s_n` insert `1` as the coefficient
and move all prior factors to the tail, and `N_n` be the signed
cyclic norm on the full `n+1` factors. For `x : C_n`, the inserted full norm projects to
`1 ⊗ N_n^Ā(q^⊗(n+1)(consEquiv(x)))`, where `N_n^Ā`
acts on the complete tensor power `Ā^⊗(n+1)`. -/
theorem normalizationLevelMap_consInsert_norm (n : ℕ) (x : A ⊗[k] TensorPower k n A) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n (TensorPower.consNorm k A n x)) =
      1 ⊗ₜ[k] TensorPower.norm k (ModuleCat.Algebra.Hochschild.quotientCarrier k A) n
        (TensorPower.quotientMap (ModuleCat.Algebra.Hochschild.unitSubmodule k A) (n + 1)
          (TensorPower.consEquiv k A n x)) := by
  rw [normalizationLevelMap_consInsert, TensorPower.consNorm_coordinates]
  exact congrArg (fun a => (1 : A) ⊗ₜ[k] a)
    (TensorPower.norm_natural (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ n
      (TensorPower.consEquiv k A n x))

/-- Let `k` be a commutative ring and `A` a `k`-module with
distinguished element `1`. Put `Ā=A/(k·1)`, `q : A → Ā`,
`C_n=A ⊗[k] A^⊗n`, and `C̄_n=A ⊗[k] Ā^⊗n`.
Let `p_n=id_A ⊗ q^⊗n`, `s_n` insert `1` as the coefficient
and move all prior factors to the tail, and `N_n` be the signed
cyclic norm on the full `n+1` factors. Rotating an inserted `1` puts it into a quotient-tail
position, so `p_(n+1)(t_(n+1)(s_n(x)))=0`. -/
theorem normalizationLevelMap_cyclic_consInsert (n : ℕ)
    (x : A ⊗[k] TensorPower k n A) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consCyclicOperator k A (n + 1) (TensorPower.consInsert k A 1 n x)) =
      0 := by
  let L : A ⊗[k] TensorPower k n A →ₗ[k]
      A ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A) :=
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom.comp
      ((TensorPower.consCyclicOperator k A (n + 1)).comp (TensorPower.consInsert k A 1 n))
  have h : L = 0 := by
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m a
    change (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consCyclicOperator k A (n + 1)
          (TensorPower.consInsert k A 1 n (m ⊗ₜ[k] PiTensorProduct.tprod k a))) = 0
    erw [TensorPower.consInsert_tmul]
    let b : Fin (n + 2) → A := Fin.cons 1 (Fin.cons m a)
    change (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consCyclicOperator k A (n + 1)
          (b 0 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.tail b))) = 0
    rw [TensorPower.consCyclicOperator_tmul, map_smul]
    have hb : (fun i : Fin (n + 1) => b i.castSucc) 0 = 1 := rfl
    rw [ModuleCat.Algebra.Hochschild.normalizationLevelMap_unit_factor
      k A A (n + 1) _ _ 0 hb, smul_zero]
  exact DFunLike.congr_fun h x

/-- Let `k` be a commutative ring and `A` a `k`-module with
distinguished element `1`. Put `Ā=A/(k·1)`, `q : A → Ā`,
`C_n=A ⊗[k] A^⊗n`, and `C̄_n=A ⊗[k] Ā^⊗n`.
Let `p_n=id_A ⊗ q^⊗n`, `s_n` insert `1` as the coefficient
and move all prior factors to the tail, and `N_n` be the signed
cyclic norm on the full `n+1` factors. If a tail factor `a_i` of `m ⊗ tprod(a)` equals `1`,
then projection of its full norm followed by insertion is zero. -/
theorem normalizationLevelMap_consInsert_norm_unit_factor (n : ℕ) (m : A)
    (a : Fin n → A) (i : Fin n) (hi : a i = 1) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n
          (TensorPower.consNorm k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a))) = 0 := by
  let S := ModuleCat.Algebra.Hochschild.unitSubmodule k A
  have hx : TensorPower.quotientMap S (n + 1)
      (TensorPower.consEquiv k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0 := by
    rw [TensorPower.consEquiv_tmul]
    have hmem : PiTensorProduct.tprod k (Fin.cons m a) ∈
        TensorPower.quotientRelations S (n + 1) :=
      Submodule.subset_span ⟨Fin.cons m a,
        ⟨i.succ, by
          rw [Fin.cons_succ, hi]
          exact ModuleCat.Algebra.Hochschild.one_mem_unitSubmodule k A⟩, rfl⟩
    rw [← TensorPower.quotientMap_ker] at hmem
    exact hmem
  rw [normalizationLevelMap_consInsert_norm]
  change (1 : A) ⊗ₜ[k] TensorPower.norm k
    (ModuleCat.Algebra.Hochschild.quotientCarrier k A) n
      (TensorPower.quotientMap S (n + 1)
        (TensorPower.consEquiv k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a))) = 0
  rw [hx, map_zero, TensorProduct.tmul_zero]

end GroundQuotient

section UnitalAlgebra

variable (k : Type u) (A : Type v) [CommRing k] [Ring A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The normalized regular Hochschild chain complex has
levels `C̄_n` and the induced boundary `b̄`. -/
def normalizedBComplex : ChainComplex (ModuleCat.{max u v} k) ℕ := by
  letI := regularAlgebra k A
  exact ModuleCat.Algebra.Hochschild.normalizedChainComplex k A A

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. Its degree-`n` object is the normalized chain level
`A ⊗[k] Ā^⊗n`. -/
@[simp]
theorem normalizedBComplex_X (n : ℕ) :
    (normalizedBComplex k A).X n =
      ModuleCat.Algebra.Hochschild.normalizedChainLevel k A A n := rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The bridge to the unital coefficient
  Hochschild complex
has identity component on the regular chain level `C_n` in every
 degree `n`. -/
theorem regularUnitalComplexIso_hom_f (n : ℕ) :
    letI := regularAlgebra k A
    (regularUnitalComplexIso k A).hom.f n = 𝟙 (chainLevel k A A n) := by
  letI := regularAlgebra k A
  change (complexIsoUnital (k := k) (A := A) (M := A)).hom.f n = 𝟙 _
  exact complexIsoUnital_hom_f n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The factorwise quotient maps form the chain
  projection
`p : C_*(A) → C̄_*(A)`. -/
def normalizedProjection : bComplex k A ⟶ normalizedBComplex k A := by
  letI := regularAlgebra k A
  exact (regularUnitalComplexIso k A).hom ≫
    ModuleCat.Algebra.Hochschild.normalizationProjection k A A

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The degree-`n` projection is precisely `p_n`,
  identity
on the coefficient and quotient on every tail factor. -/
@[simp]
theorem normalizedProjection_f (n : ℕ) :
    (normalizedProjection k A).f n =
      ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A n := by
  letI := regularAlgebra k A
  change (regularUnitalComplexIso k A).hom.f n ≫
      (ModuleCat.Algebra.Hochschild.normalizationProjection k A A).f n = _
  let e : chainLevel k A A n ⟶ chainLevel k A A n :=
    (regularUnitalComplexIso k A).hom.f n
  let p : chainLevel k A A n ⟶ ModuleCat.Algebra.Hochschild.normalizedChainLevel k A A n :=
    (ModuleCat.Algebra.Hochschild.normalizationProjection k A A).f n
  have he : e = 𝟙 (chainLevel k A A n) := regularUnitalComplexIso_hom_f k A n
  have hp : p = ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A n :=
    ModuleCat.Algebra.Hochschild.normalizationProjection_f k A A n
  change e ≫ p = ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A n
  exact (congrArg (fun f : chainLevel k A A n ⟶ chainLevel k A A n => f ≫ p) he).trans
    ((Category.id_comp p).trans hp)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. Every `p_n` is epi, including degree zero. -/
instance normalizedProjection_f_epi (n : ℕ) : Epi ((normalizedProjection k A).f n) := by
  erw [normalizedProjection_f]
  exact ModuleCat.Algebra.Hochschild.normalizationLevelMap_epi k A A n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The normalized chain projection `p` is a
  quasi-isomorphism. -/
instance normalizedProjection_quasiIso : _root_.QuasiIso (normalizedProjection k A) := by
  letI := regularAlgebra k A
  change _root_.QuasiIso ((regularUnitalComplexIso k A).hom ≫
    ModuleCat.Algebra.Hochschild.normalizationProjection k A A)
  infer_instance

omit [IsScalarTower k A A] [SMulCommClass k A A] in
/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. For `x : C_n`, the projected Connes operator
  satisfies
`p_(n+1)(B_n(x))=p_(n+1)(s_n(N_n(x)))`, because the rotated
insertion term vanishes after quotienting. -/
theorem connesBoundary_normalization (n : ℕ) (x : chainLevel k A A n) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        ((connesBoundary k A n).hom x) =
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n (TensorPower.consNorm k A n x)) := by
  rw [connesBoundary, connesBoundaryWith_apply, map_sub]
  change (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
      (TensorPower.consInsert k A 1 n (TensorPower.consNorm k A n x)) -
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
      (TensorPower.consCyclicOperator k A (n + 1)
        (TensorPower.consInsert k A 1 n (TensorPower.consNorm k A n x))) = _
  rw [normalizationLevelMap_cyclic_consInsert, sub_zero]

omit [IsScalarTower k A A] [SMulCommClass k A A] in
/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. If a representative tail factor `a_i` equals `1`,
then `p_(n+1)(B_n(m ⊗ tprod(a)))=0`. -/
theorem connesBoundary_normalization_unit_factor (n : ℕ) (m : A) (a : Fin n → A)
    (i : Fin n) (hi : a i = 1) :
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        ((connesBoundary k A n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0 := by
  rw [connesBoundary_normalization]
  exact normalizationLevelMap_consInsert_norm_unit_factor k A n m a i hi

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. Under the coefficient-bar identification with `C_n`,
`B_n` followed by `p_(n+1)` annihilates all degenerate simplices
obtained by inserting a unit tail factor. -/
theorem connesBoundary_normalization_degeneracies (n : ℕ) :
    letI := regularAlgebra k A
    DoldKan.DegeneraciesVanish
      ((ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A A n).hom ≫
        connesBoundary k A n ≫
          ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)) := by
  letI := regularAlgebra k A
  cases n with
  | zero =>
      exact (DoldKan.degeneraciesVanish_zero_iff_true _).mpr True.intro
  | succ n =>
      apply (DoldKan.degeneraciesVanish_succ_iff _).mpr
      intro i
      let f : chainLevel k A A (n + 1) ⟶
          ModuleCat.Algebra.Hochschild.normalizedChainLevel k A A (n + 2) :=
        connesBoundary k A (n + 1) ≫
          ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 2)
      have hf : ModuleCat.Algebra.Hochschild.degeneracy k A A n i ≫ f = 0 := by
        apply ModuleCat.hom_ext
        apply ModuleCat.Algebra.Hochschild.tensorPower_ext
        intro m a
        change (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 2)).hom
            ((connesBoundary k A (n + 1)).hom
              ((ModuleCat.Algebra.Hochschild.degeneracy k A A n i).hom
                (m ⊗ₜ[k] PiTensorProduct.tprod k a))) = 0
        rw [ModuleCat.Algebra.Hochschild.degeneracy_tprod]
        exact connesBoundary_normalization_unit_factor k A (n + 1) m
          (ModuleCat.Algebra.Hochschild.hochschildInsertOne i a) i
            (by simp [ModuleCat.Algebra.Hochschild.hochschildInsertOne])
      apply (cancel_epi (ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A A n).inv).1
      change (ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A A n).inv ≫
          ((ModuleCat.Algebra.Hochschild.coefficientBar k A A).σ i ≫
            ((ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A A (n + 1)).hom ≫ f)) =
        (ModuleCat.Algebra.Hochschild.coefficientBarObjIso k A A n).inv ≫ 0
      calc
        _ = ModuleCat.Algebra.Hochschild.degeneracy k A A n i ≫ f := by
          simp only [ModuleCat.Algebra.Hochschild.degeneracy, Category.assoc]
        _ = 0 := hf
        _ = _ := Limits.comp_zero.symm

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The degeneracy-annihilating composite `p_(n+1)B_n`
descends uniquely to the degree-one map
`B̄_n : C̄_n → C̄_(n+1)`. -/
def normalizedBoundary (n : ℕ) :
    (normalizedBComplex k A).X n ⟶ (normalizedBComplex k A).X (n + 1) := by
  letI := regularAlgebra k A
  exact ModuleCat.Algebra.Hochschild.normalizationDescAt k A A n
    (connesBoundary k A n ≫
      ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1))
    (connesBoundary_normalization_degeneracies k A n)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The descent is characterized by the
  projection square
`p_n ≫ B̄_n = B_n ≫ p_(n+1)`. -/
@[reassoc]
theorem normalizedProjection_boundary (n : ℕ) :
    (normalizedProjection k A).f n ≫ normalizedBoundary k A n =
      connesBoundary k A n ≫ (normalizedProjection k A).f (n + 1) := by
  letI := regularAlgebra k A
  rw [normalizedProjection_f, normalizedProjection_f]
  exact ModuleCat.Algebra.Hochschild.normalizationLevelMap_descAt k A A n
    (connesBoundary k A n ≫
      ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1))
    (connesBoundary_normalization_degeneracies k A n)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. For `m : A` and a word `a : Fin n → A`,
`B̄_n(m ⊗ tprod(q∘a))=p_(n+1)(B_n(m ⊗ tprod(a)))`. -/
theorem normalizedBoundary_tmul_tprod (n : ℕ) (m : A) (a : Fin n → A) :
    (normalizedBoundary k A n).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        ((connesBoundary k A n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) := by
  letI := regularAlgebra k A
  have h := ModuleCat.Algebra.Hochschild.normalizationDescAt_tmul_tprod k A A n
    (connesBoundary k A n ≫
      ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1))
    (connesBoundary_normalization_degeneracies k A n) m a
  exact h

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The same representative value is
`p_(n+1)(s_n(N_n(m ⊗ tprod(a))))`, using the norm on full
unnormalized words before quotienting. -/
theorem normalizedBoundary_eq_projected_consInsert_norm (n : ℕ) (m : A) (a : Fin n → A) :
    (normalizedBoundary k A n).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A (n + 1)).hom
        (TensorPower.consInsert k A 1 n
          (TensorPower.consNorm k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a))) :=
  (normalizedBoundary_tmul_tprod k A n m a).trans
    (connesBoundary_normalization k A n (m ⊗ₜ[k] PiTensorProduct.tprod k a))

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. For `a : Fin(n+1) → A`, with `ρ=finRotate(n+1)`,
`B̄_n(a₀ ⊗ [a₁,…,a_n]) =
∑_(j=0)^n (-1)^(nj) • (1 ⊗ tprod(i ↦ q(a(ρ^j(i)))))`.
The quotient-tail order is the forward cyclic order. -/
theorem normalizedBoundary_tprod (n : ℕ) (a : Fin (n + 1) → A) :
    (normalizedBoundary k A n).hom
        (a 0 ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i : Fin n => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i.succ))) =
      ∑ j : Fin (n + 1), (-1 : k) ^ (n * j.val) •
        (1 ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i : Fin (n + 1) =>
            (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ
              (a ((finRotate (n + 1) ^ j.val) i)))) := by
  classical
  let S := ModuleCat.Algebra.Hochschild.unitSubmodule k A
  let Q := ModuleCat.Algebra.Hochschild.quotientCarrier k A
  let x : TensorPower k (n + 1) Q := PiTensorProduct.tprod k (fun i => S.mkQ (a i))
  have hB : (normalizedBoundary k A n).hom
      (a 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin n => S.mkQ (a i.succ))) =
      1 ⊗ₜ[k] TensorPower.norm k Q n x :=
    (normalizedBoundary_eq_projected_consInsert_norm k A n (a 0) (Fin.tail a)).trans (by
      rw [normalizationLevelMap_consInsert_norm, TensorPower.consEquiv_tmul,
        Fin.cons_self_tail, TensorPower.quotientMap_tprod])
  let ρ := TensorPower.cyclicRepresentation k Q n
  let e : Fin (n + 1) ≃ Multiplicative (ZMod (n + 1)) :=
    (ZMod.finEquiv (n + 1)).toEquiv.trans
      (Multiplicative.ofAdd.trans (Equiv.inv (Multiplicative (ZMod (n + 1)))))
  have he (i : Fin (n + 1)) :
      e i = Multiplicative.ofAdd ((-(i.val : ℤ)) : ZMod (n + 1)) := by
    change (Multiplicative.ofAdd ((ZMod.finEquiv (n + 1)) i))⁻¹ = _
    rw [← ofAdd_neg]
    apply congrArg Multiplicative.ofAdd
    have hFin : (ZMod.finEquiv (n + 1)) i = (i.val : ZMod (n + 1)) :=
      (ZMod.natCast_zmod_val ((ZMod.finEquiv (n + 1)) i)).symm
    have hInt : ((i.val : ℤ) : ZMod (n + 1)) = (i.val : ZMod (n + 1)) :=
      Int.cast_natCast i.val
    exact congrArg (fun z : ZMod (n + 1) => -z) (hFin.trans hInt.symm)
  have hNorm : TensorPower.norm k Q n x =
      ∑ j : Fin (n + 1), ρ (Multiplicative.ofAdd ((-(j.val : ℤ)) : ZMod (n + 1))) x := by
    have hr : ρ.norm = ∑ j : Fin (n + 1), ρ (e j) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    have hr' : ρ.norm =
        ∑ j : Fin (n + 1), ρ (Multiplicative.ofAdd ((-(j.val : ℤ)) : ZMod (n + 1))) :=
      hr.trans (Finset.sum_congr rfl fun j _ => congrArg ρ (he j))
    rw [TensorPower.norm_eq_representation_norm]
    have h := congrArg (fun f : Module.End k (TensorPower k (n + 1) Q) => f x) hr'
    simpa only [LinearMap.sum_apply] using h
  rw [hB, hNorm, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (1 : A) ⊗ₜ[k]
      TensorPower.cyclicRepresentation k Q n
        (Multiplicative.ofAdd ((-(j.val : ℤ)) : ZMod (n + 1)))
        (PiTensorProduct.tprod k (fun i => S.mkQ (a i))) = _
  rw [TensorPower.cyclicRepresentation_inverse_natCast_tprod, TensorProduct.tmul_smul]

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. On the degree-zero representative `a ⊗ ()`,
`B̄₀(a ⊗ ())=1 ⊗ q(a)`. -/
theorem normalizedBoundary_zero_tprod (a : A) :
    (normalizedBoundary k A 0).hom
        (a ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i : Fin 0 => (Fin.elim0 i :
            ModuleCat.Algebra.Hochschild.quotientCarrier k A))) =
      1 ⊗ₜ[k] PiTensorProduct.tprod k
        (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ a) := by
  let S := ModuleCat.Algebra.Hochschild.unitSubmodule k A
  have he : (fun i : Fin 0 => S.mkQ (Fin.elim0 i : A)) =
      (fun i : Fin 0 => (Fin.elim0 i : A ⧸ S)) := by
    funext i
    exact Fin.elim0 i
  have h := normalizedBoundary_tmul_tprod k A 0 a
    (fun i : Fin 0 => (Fin.elim0 i : A))
  change (normalizedBoundary k A 0).hom
      (a ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => S.mkQ (Fin.elim0 i))) = _ at h
  rw [he] at h
  have hUnit :
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A 1).hom
        (a ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : A))) = 0 :=
    ModuleCat.Algebra.Hochschild.normalizationLevelMap_unit_factor k A A 1 a _ 0 rfl
  exact h.trans (by
    rw [connesBoundary_zero_tprod, map_add,
      ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod, hUnit, add_zero])

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. In degree one,
`B̄₁(a ⊗ q(b))=1 ⊗ tprod(q(a),q(b))-1 ⊗ tprod(q(b),q(a))`.
The two terms have positive and negative signs respectively. -/
theorem normalizedBoundary_one_tprod (a b : A) :
    (normalizedBoundary k A 1).hom
        (a ⊗ₜ[k] PiTensorProduct.tprod k
          (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ b)) =
      1 ⊗ₜ[k] PiTensorProduct.tprod k
        (Fin.cons ((ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ a)
          (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ b)) -
        1 ⊗ₜ[k] PiTensorProduct.tprod k
          (Fin.cons ((ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ b)
            (fun _ : Fin 1 => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ a)) := by
  let S := ModuleCat.Algebra.Hochschild.unitSubmodule k A
  have hPair (x y : A) :
      (fun i : Fin 2 => S.mkQ ((Fin.cons (α := fun _ : Fin 2 => A) x (fun _ : Fin 1 => y)) i)) =
        Fin.cons (α := fun _ : Fin 2 => A ⧸ S) (S.mkQ x) (fun _ : Fin 1 => S.mkQ y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hUnit (x y : A) :
      (ModuleCat.Algebra.Hochschild.normalizationLevelMap k A A 2).hom
        (x ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons 1 (fun _ : Fin 1 => y))) = 0 :=
    ModuleCat.Algebra.Hochschild.normalizationLevelMap_unit_factor k A A 2 x _ 0 rfl
  have h := normalizedBoundary_tmul_tprod k A 1 a (fun _ : Fin 1 => b)
  exact h.trans (by
    rw [connesBoundary_one_tprod, map_sub, map_add, map_sub, hUnit, hUnit,
      ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod,
      ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod,
      hPair a b, hPair b a, add_zero, sub_zero]
    dsimp only [S]
    rfl)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The normalized Connes maps satisfy
`B̄_n ≫ B̄_(n+1)=0`. -/
theorem normalizedBoundary_square (n : ℕ) :
    normalizedBoundary k A n ≫ normalizedBoundary k A (n + 1) = 0 := by
  let P : ChainComplex (ModuleCat.{max u v} k) ℕ := bComplex k A
  let K : ChainComplex (ModuleCat.{max u v} k) ℕ := normalizedBComplex k A
  let q : P ⟶ K := normalizedProjection k A
  have hq₀ : q.f n ≫ normalizedBoundary k A n =
      connesBoundary k A n ≫ q.f (n + 1) := normalizedProjection_boundary k A n
  have hq₁ : q.f (n + 1) ≫ normalizedBoundary k A (n + 1) =
      connesBoundary k A (n + 1) ≫ q.f (n + 2) :=
    normalizedProjection_boundary k A (n + 1)
  apply (cancel_epi (q.f n)).1
  change q.f n ≫ (normalizedBoundary k A n ≫ normalizedBoundary k A (n + 1)) =
    q.f n ≫ (0 : K.X n ⟶ K.X (n + 2))
  calc
    _ = (q.f n ≫ normalizedBoundary k A n) ≫ normalizedBoundary k A (n + 1) :=
      (Category.assoc _ _ _).symm
    _ = (connesBoundary k A n ≫ q.f (n + 1)) ≫ normalizedBoundary k A (n + 1) :=
      congrArg (fun a => a ≫ normalizedBoundary k A (n + 1)) hq₀
    _ = connesBoundary k A n ≫ (q.f (n + 1) ≫ normalizedBoundary k A (n + 1)) :=
      Category.assoc _ _ _
    _ = connesBoundary k A n ≫ (connesBoundary k A (n + 1) ≫ q.f (n + 2)) :=
      congrArg (fun a => connesBoundary k A n ≫ a) hq₁
    _ = (connesBoundary k A n ≫ connesBoundary k A (n + 1)) ≫ q.f (n + 2) :=
      (Category.assoc _ _ _).symm
    _ = 0 := (congrArg (fun a : P.X n ⟶ P.X (n + 2) => a ≫ q.f (n + 2))
      (connesBoundary_square k A n)).trans Limits.zero_comp
    _ = _ := Limits.comp_zero.symm

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. In degree `n+1`, the mixed relation is
`B̄_(n+1) ≫ b̄_(n+2,n+1) + b̄_(n+1,n) ≫ B̄_n=0`. -/
theorem normalizedBoundary_mixed (n : ℕ) :
    normalizedBoundary k A (n + 1) ≫ (normalizedBComplex k A).d (n + 2) (n + 1) +
        (normalizedBComplex k A).d (n + 1) n ≫ normalizedBoundary k A n = 0 := by
  let P : ChainComplex (ModuleCat.{max u v} k) ℕ := bComplex k A
  let K : ChainComplex (ModuleCat.{max u v} k) ℕ := normalizedBComplex k A
  let q : P ⟶ K := normalizedProjection k A
  have hA : q.f (n + 1) ≫
      (normalizedBoundary k A (n + 1) ≫ K.d (n + 2) (n + 1)) =
      (connesBoundary k A (n + 1) ≫ P.d (n + 2) (n + 1)) ≫ q.f (n + 1) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ K.d (n + 2) (n + 1))
        (normalizedProjection_boundary k A (n + 1))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun a => connesBoundary k A (n + 1) ≫ a)
            (q.comm (n + 2) (n + 1))).trans (Category.assoc _ _ _).symm)))
  have hB : q.f (n + 1) ≫ (K.d (n + 1) n ≫ normalizedBoundary k A n) =
      (P.d (n + 1) n ≫ connesBoundary k A n) ≫ q.f (n + 1) := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ normalizedBoundary k A n) (q.comm (n + 1) n)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun a => P.d (n + 1) n ≫ a)
            (normalizedProjection_boundary k A n)).trans (Category.assoc _ _ _).symm)))
  apply (cancel_epi (q.f (n + 1))).1
  change q.f (n + 1) ≫
      (normalizedBoundary k A (n + 1) ≫ K.d (n + 2) (n + 1) +
        K.d (n + 1) n ≫ normalizedBoundary k A n) = q.f (n + 1) ≫ 0
  rw [Preadditive.comp_add, hA, hB, ← Preadditive.add_comp,
    connesBoundary_mixed, Limits.zero_comp, Limits.comp_zero]

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. At the bottom degree,
`B̄₀ ≫ b̄_(1,0)=0`. -/
theorem normalizedBoundary_comp_d_zero :
    normalizedBoundary k A 0 ≫ (normalizedBComplex k A).d 1 0 = 0 := by
  let P : ChainComplex (ModuleCat.{max u v} k) ℕ := bComplex k A
  let K : ChainComplex (ModuleCat.{max u v} k) ℕ := normalizedBComplex k A
  let q : P ⟶ K := normalizedProjection k A
  apply (cancel_epi (q.f 0)).1
  change q.f 0 ≫ (normalizedBoundary k A 0 ≫ K.d 1 0) = q.f 0 ≫ 0
  calc
    _ = (q.f 0 ≫ normalizedBoundary k A 0) ≫ K.d 1 0 := (Category.assoc _ _ _).symm
    _ = (connesBoundary k A 0 ≫ q.f 1) ≫ K.d 1 0 :=
      congrArg (fun a => a ≫ K.d 1 0) (normalizedProjection_boundary k A 0)
    _ = connesBoundary k A 0 ≫ (q.f 1 ≫ K.d 1 0) := Category.assoc _ _ _
    _ = connesBoundary k A 0 ≫ (P.d 1 0 ≫ q.f 0) :=
      congrArg (fun a => connesBoundary k A 0 ≫ a) (q.comm 1 0)
    _ = (connesBoundary k A 0 ≫ P.d 1 0) ≫ q.f 0 := (Category.assoc _ _ _).symm
    _ = 0 := (congrArg (fun a : P.X 0 ⟶ P.X 0 => a ≫ q.f 0)
      (connesBoundary_comp_d_zero k A)).trans Limits.zero_comp
    _ = _ := Limits.comp_zero.symm

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The degree-one components `B̄_n` give a
  homotopy from
zero to zero on the normalized `b̄`-complex, expressing its
anticommutation with the differential. -/
def normalizedBoundaryHomotopy :
    Homotopy (0 : normalizedBComplex k A ⟶ normalizedBComplex k A) 0 := by
  let K := normalizedBComplex k A
  let H : ∀ i j : ℕ, (ComplexShape.down ℕ).Rel j i → (K.X i ⟶ K.X j) :=
    fun i j hij => normalizedBoundary k A i ≫ (K.XIsoOfEq (by
      change i + 1 = j at hij
      exact hij)).hom
  have hH (n : ℕ) : H n (n + 1) (by rfl) = normalizedBoundary k A n := by
    change normalizedBoundary k A n ≫ 𝟙 (K.X (n + 1)) = normalizedBoundary k A n
    exact Category.comp_id _
  have h : Homotopy.nullHomotopicMap' H = (0 : K ⟶ K) := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
        let B : K.X 0 ⟶ K.X 1 := normalizedBoundary k A 0
        let d : K.X 1 ⟶ K.X 0 := K.d 1 0
        have hf : (Homotopy.nullHomotopicMap' H).f 0 = H 0 1 (by rfl) ≫ d :=
          Homotopy.nullHomotopicMap'_f_of_not_rel_left
            (k₁ := 1) (k₀ := 0) (by rfl) (by intro l; simp [ComplexShape.down_Rel]) H
        have hB : B ≫ d = 0 := normalizedBoundary_comp_d_zero k A
        change (Homotopy.nullHomotopicMap' H).f 0 = 0
        exact hf.trans ((congrArg (fun f : K.X 0 ⟶ K.X 1 => f ≫ d) (hH 0)).trans hB)
    | succ n =>
        let d₀ : K.X (n + 1) ⟶ K.X n := K.d (n + 1) n
        let d₁ : K.X (n + 2) ⟶ K.X (n + 1) := K.d (n + 2) (n + 1)
        have hf : (Homotopy.nullHomotopicMap' H).f (n + 1) =
            d₀ ≫ H n (n + 1) (by rfl) + H (n + 1) (n + 2) (by rfl) ≫ d₁ :=
          Homotopy.nullHomotopicMap'_f
            (k₂ := n + 2) (k₁ := n + 1) (k₀ := n) (by rfl) (by rfl) H
        have hB : d₀ ≫ normalizedBoundary k A n + normalizedBoundary k A (n + 1) ≫ d₁ = 0 :=
          by simpa only [d₀, d₁, add_comm] using normalizedBoundary_mixed k A n
        have ht := congrArg₂
          (fun (a : K.X n ⟶ K.X (n + 1)) (b : K.X (n + 1) ⟶ K.X (n + 2)) => d₀ ≫ a + b ≫ d₁)
          (hH n) (hH (n + 1))
        change (Homotopy.nullHomotopicMap' H).f (n + 1) = 0
        exact hf.trans (ht.trans hB)
  exact (Homotopy.ofEq h.symm).trans (Homotopy.nullHomotopy' H)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Put `Ā=A/(k·1)` as a ground-module
quotient, `C_n=A ⊗[k] A^⊗n`, `C̄_n=A ⊗[k] Ā^⊗n`, and
`p_n=id_A ⊗ q^⊗n`. The full and normalized boundaries are
`b,b̄`, and the Connes operator is `B=(1-t)sN`. The component from degree `n` to `n+1` of the
  normalized
Connes homotopy is exactly `B̄_n`. -/
@[simp]
theorem normalizedBoundaryHomotopy_hom (n : ℕ) :
    (normalizedBoundaryHomotopy k A).hom n (n + 1) = normalizedBoundary k A n := by
  dsimp only [normalizedBoundaryHomotopy, Homotopy.trans, Homotopy.ofEq,
    Homotopy.nullHomotopy', Homotopy.nullHomotopy]
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, dif_pos rfl,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  all_goals first | exact dif_pos rfl | exact if_pos rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized `b̄,B̄` data form a
  mixed complex,
with `b̄B̄+B̄b̄=0` and `B̄²=0`. -/
def normalizedMixedComplexModel : MixedComplex (ModuleCat.{max u v} k) :=
  MixedComplex.ofBoundaryHomotopy (normalizedBComplex k A) (normalizedBoundaryHomotopy k A)
    (fun n => by simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The underlying chain complex of the
  normalized mixed
object is `C̄_*(A)`. -/
@[simp]
theorem normalizedMixedComplexModel_underlying :
    (normalizedMixedComplexModel k A).underlying = normalizedBComplex k A := rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The degree-`n` operator of the
  normalized mixed object
is the descended boundary `B̄_n`. -/
@[simp]
theorem normalizedMixedComplexModel_B (n : ℕ) :
    (normalizedMixedComplexModel k A).B n = normalizedBoundary k A n :=
      normalizedBoundaryHomotopy_hom k A n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized Connes double data
  has supported cells
`C̄_(q-p)(A)`, zero cells for `q<p`, stored vertical maps
`(-1)^p b̄`, and horizontal maps `B̄`. -/
def normalizedMixedConnesDoubleData : MixedComplex.ConnesDoubleData
  (normalizedMixedComplexModel k A) :=
  MixedComplex.ofBoundaryHomotopyConnesDoubleData (normalizedBComplex k A)
    (normalizedBoundaryHomotopy k A)
    (fun n => by simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized mixed object has
  canonical cyclic/SBI
data consisting of its Connes bicomplex, column-zero comparison,
and translation by two of its column-zero quotient. -/
def normalizedMixedGenericCyclicData : MixedComplex.GenericMixedCyclicData
  (normalizedMixedComplexModel k A) :=
  (normalizedMixedComplexModel k A).connesCyclicData

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The chain projection `p`, together with
`p_n ≫ B̄_n=B_n ≫ p_(n+1)`, is a morphism from the regular
mixed complex to the normalized mixed complex. -/
def normalizedMixedComplexProjection : connesMixedComplexModel k A ⟶
  normalizedMixedComplexModel k A :=
  MixedComplex.ofBoundaryHomotopyMap (connesBoundaryHomotopy k A)
    (fun n => by simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k A n)
    (normalizedBoundaryHomotopy k A)
    (fun n => by simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n)
    (normalizedProjection k A) (fun n => by
      simpa only [connesBoundaryHomotopy_hom, normalizedBoundaryHomotopy_hom] using
        normalizedProjection_boundary k A n)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The underlying chain map of the
  normalization mixed
morphism is the full normalized projection `p`. -/
@[simp]
theorem normalizedMixedComplexProjection_underlying :
    (normalizedMixedComplexProjection k A).underlying = normalizedProjection k A := rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized mixed bicomplex has
  both shapes
`down ℕ`, cells `C̄_(q-p)(A)` for `p≤q`, and the normalized
mixed differentials. -/
def normalizedMixedBicomplex :
    HomologicalComplex₂ (ModuleCat.{max u v} k)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (normalizedMixedConnesDoubleData k A).K

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The bicomplex of the normalized
  mixed object agrees
with that built directly from `C̄_*`, its zero Connes homotopy,
and the square-zero components `B̄`. -/
theorem normalizedMixedBicomplex_eq_original :
    normalizedMixedBicomplex k A = ChainComplex.mixedBicomplex (normalizedBComplex k A)
      (normalizedBoundaryHomotopy k A) (fun n => by
        simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n) := rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The model bicomplex in the
  normalized generic cyclic
data is `K̄`. -/
theorem normalizedMixedGenericCyclicData_model_K :
    (normalizedMixedGenericCyclicData k A).model.K = normalizedMixedBicomplex k A :=
  MixedComplex.ofBoundaryHomotopy_connesBicomplex _ _ _

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized mixed total is
  `T̄=Tot(K̄)`, with
finite diagonal sum `T̄_n=⊕_(2p≤n) C̄_(n-2p)(A)`. -/
def normalizedMixedTotal : ChainComplex (ModuleCat.{max u v} k) ℕ :=
  (HomologicalComplex₂.total (normalizedMixedBicomplex k A) (ComplexShape.down ℕ))

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The mixed-complex projection
  induces the bicomplex
map `K → K̄` by the translated factorwise quotient maps. -/
def normalizedMixedProjection : connesMixedBicomplex k A ⟶ normalizedMixedBicomplex k A :=
  let P : ChainComplex (ModuleCat.{max u v} k) ℕ := bComplex k A
  let K : ChainComplex (ModuleCat.{max u v} k) ℕ := normalizedBComplex k A
  let H : Homotopy (0 : P ⟶ P) 0 := connesBoundaryHomotopy k A
  let H' : Homotopy (0 : K ⟶ K) 0 := normalizedBoundaryHomotopy k A
  let q : P ⟶ K := normalizedProjection k A
  let hSquare : ∀ n : ℕ, H.hom n (n + 1) ≫ H.hom (n + 1) (n + 2) = 0 := by
    intro n
    simpa only [H, connesBoundaryHomotopy_hom] using connesBoundary_square k A n
  let hSquare' : ∀ n : ℕ, H'.hom n (n + 1) ≫ H'.hom (n + 1) (n + 2) = 0 := by
    intro n
    simpa only [H', normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n
  let hq : ∀ n : ℕ, q.f n ≫ H'.hom n (n + 1) = H.hom n (n + 1) ≫ q.f (n + 1) := by
    intro n
    simpa only [q, H, H', connesBoundaryHomotopy_hom, normalizedBoundaryHomotopy_hom] using
      normalizedProjection_boundary k A n
  ChainComplex.mixedBicomplexMap (H := H) (hSquare := hSquare) q H' hSquare' hq

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. Column `p` of the mixed-bicomplex
  projection is the
translated column map of `p : C_* → C̄_*`, with the column's
vertical sign convention. -/
@[simp]
theorem normalizedMixedProjection_f (p : ℕ) :
    (normalizedMixedProjection k A).f p =
      ChainComplex.mixedColumnMap (normalizedProjection k A) p := rfl

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. Totalizing `K → K̄` gives the chain map
`P : T → T̄`. -/
def normalizedMixedTotalProjection : connesMixedTotal k A ⟶ normalizedMixedTotal k A :=
  HomologicalComplex₂.total.map (normalizedMixedProjection k A) (ComplexShape.down ℕ)

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The total projection `P : T → T̄`
  is a quasi-isomorphism,
from the normalization quasi-isomorphism in every translated
column and first-quadrant totalization. -/
instance normalizedMixedTotalProjection_quasiIso :
    _root_.QuasiIso (normalizedMixedTotalProjection k A) := by
  change _root_.QuasiIso (HomologicalComplex₂.total.map
    (ChainComplex.mixedBicomplexMap
      (H := connesBoundaryHomotopy k A)
      (hSquare := fun n => by
        simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k A n)
      (normalizedProjection k A) (normalizedBoundaryHomotopy k A)
      (fun n => by
        simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n)
      (fun n => by
        simpa only [connesBoundaryHomotopy_hom, normalizedBoundaryHomotopy_hom] using
          normalizedProjection_boundary k A n))
    (ComplexShape.down ℕ))
  exact ChainComplex.quasiIso_total_mixedBicomplexMap (normalizedProjection k A)
    (connesBoundaryHomotopy k A) (normalizedBoundaryHomotopy k A)
    (fun n => by
      simpa only [connesBoundaryHomotopy_hom] using connesBoundary_square k A n)
    (fun n => by
      simpa only [normalizedBoundaryHomotopy_hom] using normalizedBoundary_square k A n)
    (fun n => by
      simpa only [connesBoundaryHomotopy_hom, normalizedBoundaryHomotopy_hom] using
        normalizedProjection_boundary k A n)
    inferInstance

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The normalized total computes
  cyclic homology:
`H_n(T̄) ≅ HC_n(k,A)`, through the zigzag
`T̄ ← T → cyclicTotal(k,A)`. -/
def normalizedMixedCyclicHomologyIso (n : ℕ) :
    (normalizedMixedTotal k A).homology n ≅ cyclicHomology k A n :=
  (asIso (HomologicalComplex.homologyMap (normalizedMixedTotalProjection k A) n)).symm ≪≫
    mixedCyclicHomologyIso k A n

/-- Let `k` be a commutative ring and `A` a unital ring with
compatible central `k`-action. Write `C_*(A),C̄_*(A)` for regular
and normalized Hochschild chains, `p : C_* → C̄_*` for factorwise
quotient projection, and `B,B̄` for their Connes operators.
Their mixed bicomplexes and totals are `K,K̄` and `T,T̄`. The forward comparison `H_n(T̄) →
  HC_n(k,A)` is
`H_n(P)⁻¹` followed by the homology map of the positive
mixed-to-cyclic inclusion. -/
theorem normalizedMixedCyclicHomologyIso_hom (n : ℕ) :
    (normalizedMixedCyclicHomologyIso k A n).hom =
      (asIso (HomologicalComplex.homologyMap (normalizedMixedTotalProjection k A) n)).inv ≫
        HomologicalComplex.homologyMap (mixedToCyclic k A) n := by
  change (asIso (HomologicalComplex.homologyMap (normalizedMixedTotalProjection k A) n)).inv ≫
      (mixedCyclicHomologyIso k A n).hom = _
  exact congrArg
    (fun f => (asIso (HomologicalComplex.homologyMap (normalizedMixedTotalProjection k A)
      n)).inv ≫ f)
    (mixedCyclicHomologyIso_hom k A n)

end UnitalAlgebra

end ModuleCat.Algebra.Hochschild.NonUnital
