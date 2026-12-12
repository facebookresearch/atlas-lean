/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.FiniteAdeleDensity
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Tactic

/-!
# Strong approximation for the special linear group over the finite adeles

The additive approximation theorem puts both elementary root groups in the closure of
rational points. A pivot in a unimodular column can be made a unit by a row addition:
at almost all places the pivot is chosen inside the integral local ring. This gives an
elementary factorization in the adelic ring itself, without taking inverses of nonunits.

## References

* Brian Conrad, Math 248B, *Strong approximation in algebraic groups*, Proposition 1.1,
  pp. 1–2, <https://math.stanford.edu/~conrad/248BPage/handouts/strongapprox.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField IsDedekindDomain Matrix Filter Set
open scoped MatrixGroups Topology RestrictedProduct

private lemma pivotLocal {R : Type*} [CommRing R] [IsLocalRing R] (a b c d : R)
    (det : a * d - b * c = 1) : ∃ t u : R, (a + t * c) * u = 1 := by
  have h : a*(d+b)+(a+c)*(-b)=1 := by linear_combination det
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hl|hr
  · obtain ⟨u,hu⟩ := isUnit_of_mul_isUnit_left hl; refine ⟨0,u.inv,?_⟩; simp [← hu]
  · obtain ⟨u,hu⟩ := isUnit_of_mul_isUnit_left hr; refine ⟨1,u.inv,?_⟩; simp [← hu]

private lemma pivot {K : Type*} [Field K] [NumberField K] (a b c d : FiniteAdeleRing (𝓞 K) K)
    (det : a * d - b * c = 1) : ∃ t u : FiniteAdeleRing (𝓞 K) K, (a + t * c) * u = 1 := by
  classical
  let ok (v : HeightOneSpectrum (𝓞 K)) := a v ∈ v.adicCompletionIntegers K ∧
    b v ∈ v.adicCompletionIntegers K ∧ c v ∈ v.adicCompletionIntegers K ∧
      d v ∈ v.adicCompletionIntegers K
  have ev : ∀ᶠ v in cofinite, ok v := by
    filter_upwards [a.prop,b.prop,c.prop,d.prop] with v ha hb hc hd; exact ⟨ha,hb,hc,hd⟩
  have loc (v : HeightOneSpectrum (𝓞 K)) : ∃ t u : v.adicCompletion K, (a v+t*c v)*u=1 ∧
      (ok v → t ∈ v.adicCompletionIntegers K ∧ u ∈ v.adicCompletionIntegers K) := by
    have eq : a v*d v-b v*c v=1 := congrArg (fun x : FiniteAdeleRing (𝓞 K) K ↦ x v) det
    by_cases h : ok v
    · obtain ⟨ha,hb,hc,hd⟩ := h
      obtain ⟨t,u,e⟩ := pivotLocal (R := v.adicCompletionIntegers K) ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩ ⟨_,hd⟩
        (Subtype.ext eq)
      exact ⟨t,u,congrArg Subtype.val e,fun _ ↦ ⟨t.prop,u.prop⟩⟩
    · obtain ⟨t,u,e⟩ := pivotLocal _ _ _ _ eq; exact ⟨t,u,e,fun H ↦ (h H).elim⟩
  choose t u he using loc
  refine ⟨⟨t,ev.mono fun v h ↦ ((he v).2 h).1⟩,⟨u,ev.mono fun v h ↦ ((he v).2 h).2⟩,
    ?_⟩
  apply Subtype.ext; funext v; exact (he v).1

private def upper {R : Type*} [CommRing R] (x : R) : SL(2,R) :=
  ⟨!![1,x;0,1],by simp [det_fin_two]⟩
private def lower {R : Type*} [CommRing R] (x : R) : SL(2,R) :=
  ⟨!![1,0;x,1],by simp [det_fin_two]⟩
private lemma elemCont {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (upper (R := R)) ∧ Continuous (lower (R := R)) := by
  constructor <;> apply Continuous.subtype_mk <;> apply continuous_pi <;> intro i <;>
    apply continuous_pi <;> intro j <;> fin_cases i <;> fin_cases j <;>
    first | exact continuous_id | exact continuous_const

/-- **The diagonal special linear group is dense over the finite adeles of a number field.**
Every open neighborhood of a determinant-one matrix over the finite adeles contains a
matrix coming from a determinant-one matrix over the number field itself.

Source: Brian Conrad, Math 248B, *Strong approximation in algebraic groups*, Proposition 1.1,
pp. 1–2, <https://math.stanford.edu/~conrad/248BPage/handouts/strongapprox.pdf>. This is the
number-field specialization omitting all archimedean places. The adelic pivot proof is
derived here. -/
public theorem finite_adelic_sl_two_density (K : Type*) [Field K] [NumberField K] :
    DenseRange (SpecialLinearGroup.map (n := Fin 2) (algebraMap K (FiniteAdeleRing (𝓞 K) K))) := by
  classical
  let A := FiniteAdeleRing (𝓞 K) K; let f := algebraMap K A
  let j := SpecialLinearGroup.map (n := Fin 2) f
  let H := j.range.topologicalClosure
  have upper_mem (x : A) : upper x ∈ H := by
    apply (closure_mono (s := upper '' Set.range f) (t := (j.range : Set SL(2,A))) ?_)
      (elemCont.1.range_subset_closure_image_dense
        (denseRange_algebraMap_finiteAdeleRing K) ⟨x,rfl⟩)
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩; refine ⟨upper y,?_⟩
    ext i k; fin_cases i <;> fin_cases k <;> simp [j,upper,SpecialLinearGroup.map]
  have lower_mem (x : A) : lower x ∈ H := by
    apply (closure_mono (s := lower '' Set.range f) (t := (j.range : Set SL(2,A))) ?_)
      (elemCont.2.range_subset_closure_image_dense
        (denseRange_algebraMap_finiteAdeleRing K) ⟨x,rfl⟩)
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩; refine ⟨lower y,?_⟩
    ext i k; fin_cases i <;> fin_cases k <;> simp [j,lower,SpecialLinearGroup.map]
  intro g; change g ∈ H
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  have det : a*d-b*c=1 := (det_fin_two g.val).symm.trans g.prop
  obtain ⟨t,u,eu⟩ := pivot a b c d det
  let x := a+t*c; let y := b+t*d
  have xu : x*u=1 := eu
  let D : SL(2,A) := ⟨!![x,0;0,u],by simp [det_fin_two,xu]⟩
  have eqD : D=upper x * lower (-u) * upper x * upper (-1) * lower 1 * upper (-1) := by
    apply Subtype.ext
    change !![x,0;0,u] =
       !![1,x;0,1] * !![1,0;-u,1] * !![1,x;0,1] * !![1,-1;0,1] * !![1,0;1,1] * !![1,-1;0,1]
    simp only [Matrix.mul_fin_two]; apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;> dsimp <;>
      first | linear_combination x*xu | linear_combination -xu | linear_combination xu | ring
  have memD : D ∈ H := by
    rw [eqD]; repeat' first | apply H.mul_mem | apply upper_mem | apply lower_mem
  have euro : x*d-y*c=1 := by dsimp [x,y]; linear_combination det
  have hy : u+c*u*y=d := by linear_combination d*xu-u*euro
  have eqg : g=upper (-t) * (lower (c*u)*D*upper (u*y)) := by
    apply Subtype.ext; change g.val=!![1,-t;0,1]*(!![1,0;c*u,1]*!![x,0;0,u]*!![1,u*y;0,1])
    simp only [Matrix.mul_fin_two]; apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;> dsimp
    · change a=_; dsimp only [x] at xu ⊢; linear_combination t*c*xu
    · change b=_; linear_combination -(y-t*c*u*y)*xu + t*hy
    · change c=_; linear_combination -c*xu
    · change d=_; linear_combination -(c*u*y)*xu-hy
  rw [eqg]; exact H.mul_mem (upper_mem _) (H.mul_mem (H.mul_mem (lower_mem _) memD) (upper_mem _))

end MathlibExt.NumberTheory
