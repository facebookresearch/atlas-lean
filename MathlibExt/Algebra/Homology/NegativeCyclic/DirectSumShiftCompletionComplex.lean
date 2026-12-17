/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletedDifference
meta import Lean.Elab.Tactic.Omega

/-!
# Actual native completion complex of the original shift coordinates

For $W=\prod_{N\ge0}(\mathbb N\to_0k)$, the completed two-term
complex has $W$ in degrees $-1$ and $0$, with the original differential
$\partial(x)_N=sx_{N+1}-x_N$. Every other term is zero.

The degree terms are actual supported submodules of $W\oplus W$,
with canonical lower and upper readouts. The native adjacent differential
reads as the same original completed coordinate map. Its comparison to
the native Roos difference has the explicit minus sign already proved.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Original ambient module of the completed shift coordinates.**

For $W=\prod_{N\ge0}V$, the fixed ambient module is $W\oplus W$, with the original
lower coordinates in the first factor and positive-weight upper coordinates
in the second factor.

Source: derived here. -/
abbrev directSumShiftCompletionAmbient :=
  directSumShiftCompletedCoordinates k × directSumShiftCompletedCoordinates k

/-- **Actual supported degree submodule of the completed coordinates.**

The degree-$n$ submodule consists of pairs $(x,y)$ with $x=0$ unless
$n=-1$, and $y=0$ unless $n=0$. Thus all other native terms are zero.

Source: derived here. -/
def directSumShiftCompletionDegree (n : ℤ) :
    Submodule k (directSumShiftCompletionAmbient k) where
  carrier := {z | (n = -1 ∨ z.1 = 0) ∧ (n = 0 ∨ z.2 = 0)}
  zero_mem' := ⟨Or.inr rfl, Or.inr rfl⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · by_cases h : n = -1
      · exact Or.inl h
      · exact Or.inr (by simp [hx.1.resolve_left h, hy.1.resolve_left h])
    · by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (by simp [hx.2.resolve_left h, hy.2.resolve_left h])
  smul_mem' := by
    intro a x hx
    constructor
    · by_cases h : n = -1
      · exact Or.inl h
      · exact Or.inr (by simp [hx.1.resolve_left h])
    · by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (by simp [hx.2.resolve_left h])

/-- **Actual adjacent linear differential of the completed-coordinate complex.**

At $n=-1$, the map sends $(x,0)$ to $(0,\partial_Nx)$; at every
other degree the map is zero. Its target lies in the original next-degree
submodule.

Source: derived here. -/
def directSumShiftCompletionDegreeDifferential (n : ℤ) :
    directSumShiftCompletionDegree k n →ₗ[k] directSumShiftCompletionDegree k (n + 1) where
  toFun z := ⟨(0, if n = -1 then directSumShiftCompletedDifferential k z.val.1 else 0), by
    constructor
    · exact Or.inr rfl
    · by_cases h : n = -1
      · exact Or.inl (by omega)
      · exact Or.inr (by simp only [if_neg h])⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : n = -1 <;> simp [h]
  map_smul' a x := by
    apply Subtype.ext
    by_cases h : n = -1 <;> simp [h]

/-- **Square-zero of the native completed-coordinate differential.**

The adjacent differential has image in the upper factor, where the next
map is zero. Thus its actual square is zero in every degree.

Source: derived here. -/
theorem directSumShiftCompletionDegreeDifferential_square (n : ℤ)
    (x : directSumShiftCompletionDegree k n) :
    directSumShiftCompletionDegreeDifferential k (n + 1)
      (directSumShiftCompletionDegreeDifferential k n x) = 0 := by
  apply Subtype.ext
  by_cases h : n + 1 = -1 <;>
    simp [directSumShiftCompletionDegreeDifferential, h]

/-- **Literal native cochain complex of the completed shift coordinates.**

The native complex has the supported terms above and the original
completed differential $\partial$. Its square-zero proof uses these
actual linear maps, with both original completed coordinate factors.

Source: derived here. -/
def directSumShiftCompletionComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (directSumShiftCompletionDegree k n))
    (fun n => ModuleCat.ofHom (directSumShiftCompletionDegreeDifferential k n))
    (fun n => by
      ext x
      exact directSumShiftCompletionDegreeDifferential_square k n x)

/-- **Original adjacent differential of the native completion complex.**

The native differential in each pair of adjacent degrees is the module
morphism of the explicit original degree differential.

Source: derived here. -/
@[simp]
theorem directSumShiftCompletionComplex_d (n : ℤ) :
    (directSumShiftCompletionComplex k).d n (n + 1) =
      ModuleCat.ofHom (directSumShiftCompletionDegreeDifferential k n) :=
  CochainComplex.of_d _ _ _ n

/-- **Canonical original lower-degree readout.**

The native term in degree $-1$ is isomorphic to $W$ by the first
projection, with inverse $x\mapsto(x,0)$. These are the literal original
lower coordinates.

Source: derived here. -/
def directSumShiftCompletionLowerIso :
    (directSumShiftCompletionComplex k).X (-1) ≅
      ModuleCat.of k (directSumShiftCompletedCoordinates k) where
  hom := ModuleCat.ofHom
    { toFun := fun z => z.val.1
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  inv := ModuleCat.ofHom
    { toFun := fun x => ⟨(x, 0), ⟨Or.inl rfl, Or.inr rfl⟩⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  hom_inv_id := by
    ext z
    apply Subtype.ext
    have hz : z.val.2 = 0 := z.property.2.resolve_left (by omega)
    simp only [hz]
    rfl
  inv_hom_id := by ext x; rfl

/-- **Canonical original upper-degree readout.**

The native term in degree zero is isomorphic to $W$ by the second
projection, with inverse $y\mapsto(0,y)$. These are the original
positive-weight upper coordinates.

Source: derived here. -/
def directSumShiftCompletionUpperIso :
    (directSumShiftCompletionComplex k).X 0 ≅
      ModuleCat.of k (directSumShiftCompletedCoordinates k) where
  hom := ModuleCat.ofHom
    { toFun := fun z => z.val.2
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  inv := ModuleCat.ofHom
    { toFun := fun y => ⟨(0, y), ⟨Or.inr rfl, Or.inl rfl⟩⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  hom_inv_id := by
    ext z
    apply Subtype.ext
    have hz : z.val.1 = 0 := z.property.1.resolve_left (by omega)
    simp only [hz]
    rfl
  inv_hom_id := by ext y; rfl

/-- **Original completed differential read through the native degree charts.**

The actual degree-$-1$ to degree-zero differential reads as
$\partial(x)_i=sx_{i+1}-x_i$. The equation uses the same lower and
upper original coordinates, with no comparison isomorphism hypothesis.

Source: derived here. -/
theorem directSumShiftCompletionComplex_d_readout :
    (directSumShiftCompletionLowerIso k).inv ≫
        (directSumShiftCompletionComplex k).d (-1) 0 ≫
        (directSumShiftCompletionUpperIso k).hom =
      ModuleCat.ofHom (directSumShiftCompletedDifferential k) := by
  change (directSumShiftCompletionLowerIso k).inv ≫
      (directSumShiftCompletionComplex k).d (-1) ((-1 : ℤ) + 1) ≫
      (directSumShiftCompletionUpperIso k).hom = _
  rw [directSumShiftCompletionComplex_d]
  ext x
  rfl

end CochainComplex.NegativeCyclic
