/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveHomotopy
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingOpposite
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Null homotopies into split complexes with injective homology

Taking the opposite category turns injective homology objects into
projective ones. The native homology-op isomorphism and the original
homology-map square retain the actual homology objects and maps. The
split-source zero-homology criterion in the opposite category therefore
constructs a null homotopy, and native `Homotopy.unop` returns it to the
original category. All complex shapes and index universes are allowed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- In an abelian category, an actual splitting of `L` makes each
homology object a strict retract of its corresponding term. An injective
term therefore gives an injective original homology object. -/
theorem Splitting.injectiveHomologyOfInjectiveTerm
    (s : Splitting L) (i : ι) [Injective (L.X i)] : Injective (L.homology i) := by
  let r : Retract (L.homology i) (L.X i) :=
    { i := s.homologyInclusion.f i
      r := s.homologyProjection.f i
      retract := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
          congrArg (fun a : homologyZeroComplex L ⟶ homologyZeroComplex L => a.f i)
            s.homologyInclusion_homologyProjection }
  exact r.injective

/-- Let `f : K → L` be a map of arbitrary-shape complexes in an abelian
category. An actual splitting of `L` and injectivity of its original
homology objects construct a null homotopy whenever `Hᵢ(f)=0` for every
degree. The opposite-complex proof uses the native homology-op square and
the original map; no bound or K-injectivity certificate is assumed. -/
def Splitting.nullHomotopyOfHomologyZeroInjective
    (s : Splitting L) (f : K ⟶ L) [∀ i, Injective (L.homology i)]
    (hf : ∀ i, homologyMap f i = 0) : Homotopy f 0 := by
  letI : ∀ i, Projective (L.op.homology i) := fun i =>
    Projective.of_iso (L.homologyOp i).symm inferInstance
  let fop : L.op ⟶ K.op := (opFunctor C c).map f.op
  have hop (i : ι) : homologyMap fop i = 0 := by
    apply (cancel_mono (K.homologyOp i).hom).1
    change homologyMap ((opFunctor C c).map f.op) i ≫ (K.homologyOp i).hom =
      (0 : L.op.homology i ⟶ K.op.homology i) ≫ (K.homologyOp i).hom
    rw [homologyOp_hom_naturality (φ := f) (i := i), hf i, op_zero,
      comp_zero, zero_comp]
  let h := s.op.nullHomotopyOfHomologyZero fop hop
  have hleft : (unopFunctor C c.symm).map fop.op = f := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  have hright : (unopFunctor C c.symm).map (0 : L.op ⟶ K.op).op = 0 := by
    rw [op_zero, Functor.map_zero]
  exact (Homotopy.ofEq hleft.symm).trans
    (h.unop.trans (Homotopy.ofEq hright))

end HomologicalComplex
