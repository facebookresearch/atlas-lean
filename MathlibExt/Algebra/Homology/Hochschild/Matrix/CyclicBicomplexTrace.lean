/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.ConnesTrace
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Generalized matrix trace on the full cyclic bicomplex

For a commutative ground ring k and a possibly noncommutative unital k-algebra A,
the closed-cycle matrix trace commutes with the full and truncated Hochschild
boundaries, signed cyclic rotation and its norm. It therefore maps the full cyclic
bicomplex and its total.

Top-left zero extension preserves this map, including the empty matrix stage.
An independent extra module-carrier height is allowed by the native induced
complex functors. No integer is inverted and no nontriviality, flatness or
homology-isomorphism premise is imposed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

universe u v t

namespace ModuleCat.Algebra.Hochschild.Matrix

variable (k : Type u) [CommRing k]

section CyclicModule

variable (A : Type v) [AddCommGroup A] [Module k A]

private theorem trace_cyclic_power (r n j : ℕ) :
    (generalizedTrace k (Fin r) n).comp
        (TensorPower.consCyclicOperator k (Matrix (Fin r) (Fin r) A) n ^ j) =
      (TensorPower.consCyclicOperator k A n ^ j).comp (generalizedTrace k (Fin r) n) := by
  induction j with
  | zero =>
      apply LinearMap.ext
      intro x
      rfl
  | succ j ih =>
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, pow_succ, Module.End.mul_apply]
      exact (LinearMap.congr_fun ih
        (TensorPower.consCyclicOperator k (Matrix (Fin r) (Fin r) A) n x)).trans
          (congrArg (TensorPower.consCyclicOperator k A n ^ j)
            (LinearMap.congr_fun (generalizedTrace_cyclic k A (Fin r) n).symm x))

/-- Generalized trace commutes with the whole signed cyclic norm in every degree. -/
theorem generalizedTrace_norm (r n : ℕ) :
    (generalizedTrace k (Fin r) n).comp
        (TensorPower.consNorm k (Matrix (Fin r) (Fin r) A) n) =
      (TensorPower.consNorm k A n).comp (generalizedTrace k (Fin r) n) := by
  rw [TensorPower.consNorm_eq_sum, TensorPower.consNorm_eq_sum]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact LinearMap.congr_fun (trace_cyclic_power k A r n j) x

end CyclicModule

section Algebra

variable (A : Type v) [Ring A] [Algebra k A]

/-- Generalized trace commutes with the truncated boundary b-prime, including degree zero. -/
theorem generalizedTrace_bPrime (r n : ℕ) :
    (generalizedTrace k (Fin r) n).comp
        ((NonUnital.bPrimeComplex k (Matrix (Fin r) (Fin r) A)).d (n + 1) n).hom =
      ((NonUnital.bPrimeComplex k A).d (n + 1) n).hom.comp
        (generalizedTrace k (Fin r) (n + 1)) := by
  let S (i : ℕ) := NonUnital.chainLevel k (Matrix (Fin r) (Fin r) A)
    (Matrix (Fin r) (Fin r) A) i
  let T (i : ℕ) := NonUnital.chainLevel k A A i
  let dS : S (n + 1) ⟶ S n :=
    (NonUnital.bPrimeComplex k (Matrix (Fin r) (Fin r) A)).d (n + 1) n
  let dT : T (n + 1) ⟶ T n := (NonUnital.bPrimeComplex k A).d (n + 1) n
  have hS : dS = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
      NonUnital.regularFace k (Matrix (Fin r) (Fin r) A) n i.castSucc :=
    NonUnital.bPrimeComplex_d k (Matrix (Fin r) (Fin r) A) n
  have hT : dT = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • NonUnital.regularFace k A n i.castSucc :=
    NonUnital.bPrimeComplex_d k A n
  apply LinearMap.ext
  intro x
  have hs := ConcreteCategory.congr_hom hS x
  have ht := ConcreteCategory.congr_hom hT (generalizedTrace k (Fin r) (n + 1) x)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply] at hs ht
  change generalizedTrace k (Fin r) n (dS.hom x) =
    dT.hom (generalizedTrace k (Fin r) (n + 1) x)
  calc
    _ = generalizedTrace k (Fin r) n
        (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
          (NonUnital.regularFace k (Matrix (Fin r) (Fin r) A) n i.castSucc).hom x) :=
      congrArg (generalizedTrace k (Fin r) n) hs
    _ = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        generalizedTrace k (Fin r) n
          ((NonUnital.regularFace k (Matrix (Fin r) (Fin r) A) n i.castSucc).hom x) := by
      simp only [map_sum, map_zsmul]
    _ = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        (NonUnital.regularFace k A n i.castSucc).hom
          (generalizedTrace k (Fin r) (n + 1) x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z => (-1 : ℤ) ^ i.val • z)
        (LinearMap.congr_fun (trace_regularFace k A r n i.castSucc) x)
    _ = _ := ht.symm

/-- The closed-cycle matrix trace gives a morphism of the full b/b-prime cyclic bicomplex. -/
def cyclicBicomplexTrace (r : ℕ) :
    NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A) ⟶
      NonUnital.cyclicBicomplex k A := by
  let S (n : ℕ) := NonUnital.chainLevel k (Matrix (Fin r) (Fin r) A)
    (Matrix (Fin r) (Fin r) A) n
  let T (n : ℕ) := NonUnital.chainLevel k A A n
  let tr (n : ℕ) : S n ⟶ T n := ModuleCat.ofHom (generalizedTrace k (Fin r) n)
  refine HomologicalComplex₂.homMk (fun pq => tr pq.2) ?_ ?_
  · intro p p' q hpp
    change p' + 1 = p at hpp
    subst p
    rw [NonUnital.cyclicBicomplex_horizontal, NonUnital.cyclicBicomplex_horizontal]
    change tr q ≫
        (if Even p' then 𝟙 _ - NonUnital.cyclicMap k A q else NonUnital.normMap k A q) =
      (if Even p' then 𝟙 _ -
        NonUnital.cyclicMap k (Matrix (Fin r) (Fin r) A) q else
          NonUnital.normMap k (Matrix (Fin r) (Fin r) A) q) ≫ tr q
    by_cases hp : Even p'
    · rw [if_pos hp, if_pos hp]
      apply ModuleCat.hom_ext
      change (LinearMap.id - TensorPower.consCyclicOperator k A q).comp
          (generalizedTrace k (Fin r) q) =
        (generalizedTrace k (Fin r) q).comp
          (LinearMap.id - TensorPower.consCyclicOperator k (Matrix (Fin r) (Fin r) A) q)
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      exact congrArg (fun z => generalizedTrace k (Fin r) q x - z)
        (LinearMap.congr_fun (generalizedTrace_cyclic k A (Fin r) q) x)
    · rw [if_neg hp, if_neg hp]
      apply ModuleCat.hom_ext
      change (TensorPower.consNorm k A q).comp (generalizedTrace k (Fin r) q) =
        (generalizedTrace k (Fin r) q).comp
          (TensorPower.consNorm k (Matrix (Fin r) (Fin r) A) q)
      exact (generalizedTrace_norm k A r q).symm
  · intro p q q' hqq
    change q' + 1 = q at hqq
    subst q
    let dS : S (q' + 1) ⟶ S q' :=
      (NonUnital.bComplex k (Matrix (Fin r) (Fin r) A)).d (q' + 1) q'
    let dS' : S (q' + 1) ⟶ S q' :=
      (NonUnital.bPrimeComplex k (Matrix (Fin r) (Fin r) A)).d (q' + 1) q'
    let dT : T (q' + 1) ⟶ T q' := (NonUnital.bComplex k A).d (q' + 1) q'
    let dT' : T (q' + 1) ⟶ T q' := (NonUnital.bPrimeComplex k A).d (q' + 1) q'
    change tr (q' + 1) ≫ (if Even p then dT else dT') =
      (if Even p then dS else dS') ≫ tr q'
    by_cases hp : Even p
    · rw [if_pos hp, if_pos hp]
      apply ModuleCat.hom_ext
      change dT.hom.comp (generalizedTrace k (Fin r) (q' + 1)) =
        (generalizedTrace k (Fin r) q').comp dS.hom
      exact (trace_regularBoundary k A r q').symm
    · rw [if_neg hp, if_neg hp]
      apply ModuleCat.hom_ext
      change dT'.hom.comp (generalizedTrace k (Fin r) (q' + 1)) =
        (generalizedTrace k (Fin r) q').comp dS'.hom
      exact (generalizedTrace_bPrime k A r q').symm

@[simp]
theorem cyclicBicomplexTrace_f_f (r p q : ℕ) :
    ((cyclicBicomplexTrace k A r).f p).f q =
      ModuleCat.ofHom (generalizedTrace k (Fin r) q) := rfl

/-- The full cyclic total trace is induced by the native totalization functor. -/
def cyclicTotalTrace (r : ℕ) :
    NonUnital.cyclicTotal k (Matrix (Fin r) (Fin r) A) ⟶ NonUnital.cyclicTotal k A :=
  HomologicalComplex₂.total.map (cyclicBicomplexTrace k A r) (ComplexShape.down ℕ)

/-- On every cyclic total summand, the total trace is the closed-cycle tensor trace. -/
@[reassoc]
theorem ι_cyclicTotalTrace (r p q n : ℕ) (h : p + q = n) :
    (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)).ιTotal
        (ComplexShape.down ℕ) p q n h ≫ (cyclicTotalTrace k A r).f n =
      ModuleCat.ofHom (generalizedTrace k (Fin r) q) ≫
        (NonUnital.cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) p q n h := by
  exact HomologicalComplex₂.ιTotal_map
    (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)) (NonUnital.cyclicBicomplex k A)
    (cyclicBicomplexTrace k A r) (ComplexShape.down ℕ) p q n h

/-- Homology of the full cyclic trace. No isomorphism conclusion is assumed or asserted. -/
def cyclicHomologyTrace (r n : ℕ) :
    NonUnital.cyclicHomology k (Matrix (Fin r) (Fin r) A) n ⟶
      NonUnital.cyclicHomology k A n :=
  HomologicalComplex.homologyMap (cyclicTotalTrace k A r) n

/-- Zero extension preserves the full cyclic bicomplex trace, including an empty source stage. -/
theorem cyclicBicomplex_zeroExtend_trace {r s : ℕ} (h : r ≤ s) :
    NonUnital.cyclicBicomplexHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h) ≫
        cyclicBicomplexTrace k A s = cyclicBicomplexTrace k A r := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    NonUnital.cyclicBicomplexHom_f_f, cyclicBicomplexTrace_f_f, cyclicBicomplexTrace_f_f]
  apply ModuleCat.hom_ext
  change (generalizedTrace k (Fin s) q).comp
      (TensorPower.consLevelMap (Matrix.zeroExtendLinear (k := k) (A := A) h) q) =
    generalizedTrace k (Fin r) q
  exact generalizedTrace_comp_zeroExtend k h q

/-- The zero-extension cyclic total map followed by trace is the source-size trace. -/
theorem cyclicTotal_zeroExtend_trace {r s : ℕ} (h : r ≤ s) :
    NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h) ≫
        cyclicTotalTrace k A s = cyclicTotalTrace k A r := by
  rw [cyclicTotalTrace, NonUnital.cyclicTotalHom, cyclicTotalTrace,
    ← HomologicalComplex₂.total.map_comp, cyclicBicomplex_zeroExtend_trace]

/-- The induced homology traces also commute with top-left zero extension. -/
theorem cyclicHomology_zeroExtend_trace {r s : ℕ} (h : r ≤ s) (n : ℕ) :
    NonUnital.cyclicHomologyMap (Matrix.zeroExtendAlgHom (k := k) (A := A) h) n ≫
        cyclicHomologyTrace k A s n = cyclicHomologyTrace k A r n := by
  let f := NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h)
  let g := cyclicTotalTrace k A s
  have he := congrArg
    (fun φ : NonUnital.cyclicTotal k (Matrix (Fin r) (Fin r) A) ⟶
      NonUnital.cyclicTotal k A => HomologicalComplex.homologyMap φ n)
    (cyclicTotal_zeroExtend_trace k A h)
  exact (HomologicalComplex.homologyMap_comp f g n).symm.trans he

/-- The empty matrix stage has the zero trace at every cyclic bicomplex cell. -/
theorem cyclicBicomplexTrace_zero : cyclicBicomplexTrace k A 0 = 0 := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change generalizedTrace k (Fin 0) q x = 0
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, map_zero]
  rfl

/-- The cyclic bicomplex trace remains defined at every independent carrier height. -/
def cyclicBicomplexTraceAtHeight (r : ℕ) :
    let U := ModuleCat.uliftFunctor.{t, max u v} k
    ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj
          (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)) ⟶
      ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A) :=
  (((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (cyclicBicomplexTrace k A r)

/-- A lifted cell is the actual lifted generalized trace on its underlying tensor. -/
theorem cyclicBicomplexTraceAtHeight_f_f_up (r p q : ℕ)
    (x : chainLevel k (Matrix (Fin r) (Fin r) A) (Matrix (Fin r) (Fin r) A) q) :
    (((cyclicBicomplexTraceAtHeight.{u, v, t} k A r).f p).f q).hom (ULift.up x) =
      ULift.up (generalizedTrace k (Fin r) q x) := rfl


/-- Native totalization of the lifted trace keeps the independent carrier-height parameter. -/
def cyclicTotalTraceAtHeight (r : ℕ) :
    let U := ModuleCat.uliftFunctor.{t, max u v} k
    HomologicalComplex₂.total
        (((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj
            (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A))) (ComplexShape.down ℕ) ⟶
      HomologicalComplex₂.total
        (((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A)) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.total.map (cyclicBicomplexTraceAtHeight.{u, v, t} k A r)
    (ComplexShape.down ℕ)

/-- A lifted total summand follows the actual lifted generalized-trace cell map. -/
@[reassoc]
theorem ι_cyclicTotalTraceAtHeight (r p q n : ℕ) (h : p + q = n) :
    let U := ModuleCat.uliftFunctor.{t, max u v} k
    let S := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
        (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A))
    let T := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A)
    HomologicalComplex₂.ιTotal S (ComplexShape.down ℕ) p q n h ≫
        (cyclicTotalTraceAtHeight.{u, v, t} k A r).f n =
      ((cyclicBicomplexTraceAtHeight.{u, v, t} k A r).f p).f q ≫
         HomologicalComplex₂.ιTotal T (ComplexShape.down ℕ) p q n h := by
  let U := ModuleCat.uliftFunctor.{t, max u v} k
  let S := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A))
  let T := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A)
  exact HomologicalComplex₂.ιTotal_map S T
    (cyclicBicomplexTraceAtHeight.{u, v, t} k A r) (ComplexShape.down ℕ) p q n h

end Algebra

end ModuleCat.Algebra.Hochschild.Matrix
