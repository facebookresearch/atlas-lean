/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseFunctorCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# A genuine coefficient obstruction at a singleton self-loop

The shape has one vertex and every possible edge, including its self-loop.
The actual differential is a natural endomorphism of its identity reader. A square-zero
integer matrix makes this transformation nonzero, while constant zero-differential tests
force any putative original coefficient to vanish.

Thus the self-loop exclusion in the general shape classification is substantive.
No K-injectivity, replacement, convergence or original hypercohomology claim is made.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace ComplexShape

/-- This actual shape has index `Unit` and `Rel i j = True` for every pair. Its two native
uniqueness fields hold because the index has one element. In particular it has a genuine
self-loop, while every two indices are related.

Source: constructed here from the native `ComplexShape` record. -/
def singletonLoopCoefficientShape : ComplexShape Unit where
  Rel := fun _ _ => True
  next_eq := by intro i j j' h h'; cases j; cases j'; rfl
  prev_eq := by intro i i' j h h'; cases i; cases i'; rfl

/-- For the constructed singleton-loop coefficient shape `c` on `Unit`, every ordered
pair of actual indices is related:
\(\forall i,j:\mathrm{Unit},\;c.\mathrm{Rel}(i,j)\).
The relation is literally `True`, including the self-loop at the unique index `()`.

Source: derived here from `singletonLoopCoefficientShape`. -/
theorem singletonLoopCoefficientShape_all_edges (i j : Unit) :
    singletonLoopCoefficientShape.Rel i j := True.intro

end ComplexShape

namespace CategoryTheory.NatTrans

/-- Let `C` be any category with zero morphisms and `c` the actual singleton-loop shape.
For the identity reader `H`, the differential is a constructed natural endomorphism:
\((D_K)^i=K.d(i,i):K^i\to K^i\). Its cochain equation is equality of the same two
differential composites; naturality is the original complex-map commutation equation.

Source: constructed here from native complex morphism and naturality fields. -/
def loopDifferentialCoefficient {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] :
    (𝟭 C).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
      (𝟭 C).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape where
  app K :=
    { f := fun i => K.d i i
      comm' := by intro i j h; cases i; cases j; rfl }
  naturality := by
    intro K L f
    ext i
    cases i
    exact f.comm () ()

/-- In `C = ModuleCat.{0} ℤ`, this actual module has carrier `ℤ × ℤ`, the usual component
addition and scalar action. It will carry the nonzero square-zero endomorphism.

Source: constructed here with native `ModuleCat.of`. -/
def integerNilpotentCoefficientModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- On the actual module `M = ModuleCat.of ℤ (ℤ × ℤ)`, the map
\(N(x,y)=(y,0):M\to M\) is an actual integer-linear morphism. The linear-map
constructor checks addition and scalar multiplication directly.

Source: constructed here with native `ModuleCat.ofHom` and `LinearMap` fields. -/
def integerNilpotentCoefficientMap :
    integerNilpotentCoefficientModule ⟶ integerNilpotentCoefficientModule :=
  ModuleCat.ofHom
    { toFun := fun x => (x.2, 0)
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; simp }

private theorem integerNilpotentCoefficientMap_sq :
    integerNilpotentCoefficientMap ≫ integerNilpotentCoefficientMap = 0 := by
  ext x <;> rfl

private theorem integerNilpotentCoefficientMap_ne_zero : integerNilpotentCoefficientMap ≠ 0 := by
  intro h
  have hx := congrArg
    (fun f : integerNilpotentCoefficientModule ⟶ integerNilpotentCoefficientModule =>
      f.hom (0, 1)) h
  have hfirst := congrArg (fun x : ℤ × ℤ => x.1) hx
  change (1 : ℤ) = 0 at hfirst
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hfirst

/-- In `ModuleCat.{0} ℤ`, for the actual singleton-loop shape, the complex has its one
term equal to `M = ℤ × ℤ` and differential `N(x,y)=(y,0)`. The actual identity-loop
differential-square equation is checked by `N ≫ N = 0`; the shape has no forbidden edge.

Source: constructed here from the actual square-zero module morphism. -/
def integerNilpotentLoopComplex :
    HomologicalComplex (ModuleCat.{0} ℤ) ComplexShape.singletonLoopCoefficientShape where
  X := fun _ => integerNilpotentCoefficientModule
  d := fun _ _ => integerNilpotentCoefficientMap
  shape := by intro i j h; exact (h True.intro).elim
  d_comp_d' := by intro i j k; exact integerNilpotentCoefficientMap_sq

/-- For the actual identity reader on `ModuleCat.{0} ℤ` and singleton-loop shape, the
constructed differential coefficient is nonzero. Its component on the actual complex
`M = ℤ × ℤ`, `d=N` is the nonzero map `N`; evaluating `N` at `(0,1)` gives `(1,0)`.

Source: derived here from the actual differential and module evaluation. -/
theorem loopDifferentialCoefficient_integer_ne_zero :
    loopDifferentialCoefficient (C := ModuleCat.{0} ℤ) ≠ 0 := by
  intro h
  have hk := congrArg
    (fun η : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape =>
      (η.app integerNilpotentLoopComplex).f ()) h
  change integerNilpotentCoefficientMap = 0 at hk
  exact integerNilpotentCoefficientMap_ne_zero hk

/-- In `C = ModuleCat.{0} ℤ`, for the actual singleton-loop shape and identity reader,
the nonzero differential coefficient is not a native extension of any original natural
transformation: \(\neg\exists\alpha:\mathrm{id}_C\to\mathrm{id}_C,\;D=H(\alpha)\).
The constant zero-differential test on `M = ℤ × ℤ` forces `α_M=0`, while the actual
square-zero complex on the same module forces `α_M=N≠0`. This one-vertex example
shows why shape connectedness alone does not remove a self-loop obstruction.

Source: derived here from actual constant and square-zero module tests. -/
theorem loopDifferentialCoefficient_integer_not_native :
    ¬ ∃ α : (𝟭 (ModuleCat.{0} ℤ)) ⟶ (𝟭 (ModuleCat.{0} ℤ)),
      loopDifferentialCoefficient (C := ModuleCat.{0} ℤ) =
        α.mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape := by
  rintro ⟨α, h⟩
  let Z := constantZeroDifferential ComplexShape.singletonLoopCoefficientShape
    integerNilpotentCoefficientModule
  have hz := congrArg
    (fun η : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape =>
      (η.app Z).f ()) h
  change (0 : integerNilpotentCoefficientModule ⟶ integerNilpotentCoefficientModule) =
    α.app integerNilpotentCoefficientModule at hz
  have hk := congrArg
    (fun η : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape =>
      (η.app integerNilpotentLoopComplex).f ()) h
  change integerNilpotentCoefficientMap = α.app integerNilpotentCoefficientModule at hk
  exact integerNilpotentCoefficientMap_ne_zero (hk.trans hz.symm)

end CategoryTheory.NatTrans
