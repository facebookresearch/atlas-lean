/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftFiniteWindow
meta import Lean.Elab.Tactic.Omega

/-!
# Native cochain complexes of the literal finite shift windows

For $V=\mathbb N\to_0k$, the length-$N$ complex has $V^{N+1}$ in
degree $-1$, $V^N$ in degree zero, and no other terms. Its actual
nonzero differential is $\partial_N(x)_i=sx_{i+1}-x_i$. Adjacent
finite cutoffs discard the last coordinate in both degrees and are
native cochain maps.

The terms below are submodules of the fixed ambient module
$V^{N+1}\oplus V^N$. This gives literal native zero terms and actual
degree readouts. The finite section and terminal kernel equivalence are
properties of the same differential, rather than supplied homology data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Original ambient module of a finite shift window.**

The fixed ambient module is $W_N=V^{N+1}\oplus V^N$, with the original
lower coordinates in the first factor and positive-weight upper coordinates
in the second factor.

Source: derived here. -/
abbrev directSumShiftWindowAmbient (N : ℕ) :=
  directSumShiftWindowLower k N × directSumShiftWindowUpper k N

/-- **Actual supported degree submodule of the finite window.**

The degree-$n$ submodule consists of pairs $(x,y)$ with $x=0$ unless
$n=-1$, and $y=0$ unless $n=0$. Thus all other native terms are zero.

Source: derived here. -/
def directSumShiftWindowDegree (N : ℕ) (n : ℤ) :
    Submodule k (directSumShiftWindowAmbient k N) where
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

/-- **Actual adjacent linear differential of the finite-window complex.**

At $n=-1$, the map sends $(x,0)$ to $(0,\partial_Nx)$; at every
other degree the map is zero. Its target lies in the original next-degree
submodule.

Source: derived here. -/
def directSumShiftWindowDegreeDifferential (N : ℕ) (n : ℤ) :
    directSumShiftWindowDegree k N n →ₗ[k] directSumShiftWindowDegree k N (n + 1) where
  toFun z := ⟨(0, if n = -1 then directSumShiftWindowDifferential k N z.val.1 else 0), by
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

/-- **Square-zero of the native finite-window differential.**

The adjacent differential has image in the upper factor, where the next
map is zero. Thus its actual square is zero in every degree.

Source: derived here. -/
theorem directSumShiftWindowDegreeDifferential_square (N : ℕ) (n : ℤ)
    (x : directSumShiftWindowDegree k N n) :
    directSumShiftWindowDegreeDifferential k N (n + 1)
      (directSumShiftWindowDegreeDifferential k N n x) = 0 := by
  apply Subtype.ext
  by_cases h : n + 1 = -1 <;>
    simp [directSumShiftWindowDegreeDifferential, h]

/-- **Literal native cochain complex of a finite shift window.**

The native complex has the supported terms above and the original
finite differential $\partial_N$. Its square-zero proof uses these
actual linear maps, including the empty upper factor at $N=0$.

Source: derived here. -/
def directSumShiftWindowComplex (N : ℕ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (directSumShiftWindowDegree k N n))
    (fun n => ModuleCat.ofHom (directSumShiftWindowDegreeDifferential k N n))
    (fun n => by
      ext x
      exact directSumShiftWindowDegreeDifferential_square k N n x)

/-- **Original adjacent differential of the native window complex.**

The native differential in each pair of adjacent degrees is the module
morphism of the explicit original degree differential.

Source: derived here. -/
@[simp]
theorem directSumShiftWindowComplex_d (N : ℕ) (n : ℤ) :
    (directSumShiftWindowComplex k N).d n (n + 1) =
      ModuleCat.ofHom (directSumShiftWindowDegreeDifferential k N n) :=
  CochainComplex.of_d _ _ _ n

/-- **Canonical original lower-degree readout.**

The native term in degree $-1$ is isomorphic to $V^{N+1}$ by the first
projection, with inverse $x\mapsto(x,0)$. These are the literal original
lower coordinates.

Source: derived here. -/
def directSumShiftWindowLowerIso (N : ℕ) :
    (directSumShiftWindowComplex k N).X (-1) ≅
      ModuleCat.of k (directSumShiftWindowLower k N) where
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

The native term in degree zero is isomorphic to $V^N$ by the second
projection, with inverse $y\mapsto(0,y)$. These are the original
positive-weight upper coordinates.

Source: derived here. -/
def directSumShiftWindowUpperIso (N : ℕ) :
    (directSumShiftWindowComplex k N).X 0 ≅
      ModuleCat.of k (directSumShiftWindowUpper k N) where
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

/-- **Original finite differential read through the native degree charts.**

The actual degree-$-1$ to degree-zero differential reads as
$\partial_N(x)_i=sx_{i+1}-x_i$. The equation uses the same lower and
upper original coordinates, with no comparison isomorphism hypothesis.

Source: derived here. -/
theorem directSumShiftWindowComplex_d_readout (N : ℕ) :
    (directSumShiftWindowLowerIso k N).inv ≫
        (directSumShiftWindowComplex k N).d (-1) 0 ≫
        (directSumShiftWindowUpperIso k N).hom =
      ModuleCat.ofHom (directSumShiftWindowDifferential k N) := by
  change (directSumShiftWindowLowerIso k N).inv ≫
      (directSumShiftWindowComplex k N).d (-1) ((-1 : ℤ) + 1) ≫
      (directSumShiftWindowUpperIso k N).hom = _
  rw [directSumShiftWindowComplex_d]
  ext x
  rfl

/-- **Original degreewise cutoff on actual window terms.**

The cutoff sends $(x,y)$ to the pair obtained by discarding the last
coordinate in each factor. It retains the same degree support condition.

Source: derived here. -/
def directSumShiftWindowDegreeDrop (N : ℕ) (n : ℤ) :
    directSumShiftWindowDegree k (N + 1) n →ₗ[k] directSumShiftWindowDegree k N n where
  toFun z := ⟨(directSumShiftWindowLowerDrop k N z.val.1,
      directSumShiftWindowUpperDrop k N z.val.2), by
    constructor
    · by_cases h : n = -1
      · exact Or.inl h
      · exact Or.inr (by simp [z.property.1.resolve_left h])
    · by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (by simp [z.property.2.resolve_left h])⟩
  map_add' := by intro x y; apply Subtype.ext; rfl
  map_smul' := by intro a x; apply Subtype.ext; rfl

/-- **Original cochain cutoff between adjacent native finite windows.**

The actual cutoff is a native cochain morphism. Its differential square
is the proven original identity
$\partial_N\operatorname{drop}=\operatorname{drop}\partial_{N+1}$.

Source: derived here. -/
def directSumShiftWindowDrop (N : ℕ) :
    directSumShiftWindowComplex k (N + 1) ⟶ directSumShiftWindowComplex k N :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (directSumShiftWindowDegreeDrop k N n))
    (fun n => by
      rw [directSumShiftWindowComplex_d, directSumShiftWindowComplex_d]
      ext z
      apply Subtype.ext
      by_cases h : n = -1
      · simpa [directSumShiftWindowDegreeDrop, directSumShiftWindowDegreeDifferential, h]
          using congrArg (fun y => ((0 : directSumShiftWindowLower k N), y))
            (directSumShiftWindowDifferential_drop k N z.val.1).symm
      · simp [directSumShiftWindowDegreeDrop, directSumShiftWindowDegreeDifferential, h])

/-- **Literal inverse cochain diagram of the original finite windows.**

The inverse diagram has the native finite-window complex at stage $N$
and the actual cutoff cochain map as every successor bond. This specifies
the original window tower before any homology or limit comparison.

Source: derived here. -/
def directSumShiftWindowTower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  Functor.ofOpSequence (fun N => directSumShiftWindowDrop k N)

end CochainComplex.NegativeCyclic
