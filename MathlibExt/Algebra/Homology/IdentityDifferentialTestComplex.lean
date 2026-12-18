/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Unbounded cochain tests with one identity differential

Every term is the chosen object, so these tests exist without a zero object.
The only nonzero differential is an identity. Their explicit maps select an arbitrary
cochain component and compare consecutive coefficient positions.

These are test complexes and maps, with no homology or K-injectivity assertion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

private theorem integerAddOneNeSelf (n : ℤ) : n + 1 ≠ n := by
  intro h
  have h' : n + 1 = n + 0 := by simpa only [add_zero] using h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (add_left_cancel h')

/-- Let `C` be a category with zero morphisms, `X : C`, and `q : ℤ`. The actual test
complex has `D_q(X)^n = X` for every integer `n`, with adjacent differential
\(d^n=\mathrm{id}_X\) if `n=q` and `d^n=0` otherwise. Its differential squares vanish
because consecutive indices cannot both equal `q`. Every term exists without a zero
object; no support bound is imposed.

Source: constructed here with native `CochainComplex.of`. -/
def identityDifferentialTestComplex (q : ℤ) (X : C) : CochainComplex C ℤ :=
  CochainComplex.of (fun _ : ℤ => X) (fun n => if n = q then 𝟙 X else 0) (by
    intro n
    by_cases hn : n = q
    · have hn' : n + 1 ≠ q := by
        intro h
        exact integerAddOneNeSelf n (h.trans hn.symm)
      simp [hn, hn']
    · simp [hn])

@[simp]
theorem identityDifferentialTestComplex_X (q n : ℤ) (X : C) :
    (identityDifferentialTestComplex q X).X n = X := rfl

@[simp]
theorem identityDifferentialTestComplex_d (q n : ℤ) (X : C) :
    (identityDifferentialTestComplex q X).d n (n + 1) =
      if n = q then 𝟙 X else 0 := by
  simp [identityDifferentialTestComplex]

/-- In a category `C` with zero morphisms and for a fixed integer `q`, the unbounded
test assignment is a genuine functor \(D_q:C\to\mathrm{CochainComplex}(C,\mathbb Z)\).
For an actual morphism `f : X ⟶ Y`, every component of `D_q.map f` is `f`, and the
identity/zero differentials verify its cochain-map equations.

Source: constructed here from the native cochain morphism and functor fields. -/
def identityDifferentialTestFunctor (q : ℤ) : C ⥤ CochainComplex C ℤ where
  obj X := identityDifferentialTestComplex q X
  map f :=
    { f := fun _ => f
      comm' := by
        rintro n _ rfl
        by_cases hn : n = q <;> simp [identityDifferentialTestComplex, hn] }
  map_id := by intro X; ext n; rfl
  map_comp := by intro X Y Z f g; ext n; rfl

@[simp]
theorem identityDifferentialTestFunctor_map_f (q n : ℤ) {X Y : C} (f : X ⟶ Y) :
    ((identityDifferentialTestFunctor q).map f).f n = f := rfl

/-- Let `C` have zero morphisms and `K : CochainComplex C ℤ` be arbitrary. For `q : ℤ`,
the actual map \(e_{K,q}:D_q(K^q)\to K\) has component `id` at `q`, component
`K.d q (q+1)` at `q+1`, and zero elsewhere. Its cochain equations use exactly the
identity at `q` and the actual differential-square equation of `K`.

Source: constructed here using the native cochain morphism fields. -/
def identityDifferentialTestToComplex (K : CochainComplex C ℤ) (q : ℤ) :
    identityDifferentialTestComplex q (K.X q) ⟶ K := by
  let l (n : ℤ) : K.X q ⟶ K.X n :=
    if hn : n = q then eqToHom (by rw [hn])
    else if n = q + 1 then K.d q n else 0
  refine { f := l, comm' := by
    rintro n _ rfl
    by_cases hn : n = q
    · subst n
      simp [l, identityDifferentialTestComplex, integerAddOneNeSelf q]
    · by_cases hn' : n = q + 1
      · simpa [l, identityDifferentialTestComplex, hn, hn'] using K.d_comp_d q n (n + 1)
      · simp [l, identityDifferentialTestComplex, hn, hn'] }

@[simp]
theorem identityDifferentialTestToComplex_f_self (K : CochainComplex C ℤ) (q : ℤ) :
    (identityDifferentialTestToComplex K q).f q = 𝟙 (K.X q) := by
  simp [identityDifferentialTestToComplex]

@[simp]
theorem identityDifferentialTestToComplex_f_next (K : CochainComplex C ℤ) (q : ℤ) :
    (identityDifferentialTestToComplex K q).f (q + 1) = K.d q (q + 1) := by
  simp [identityDifferentialTestToComplex, integerAddOneNeSelf q]

/-- In a category `C` with zero morphisms, for an object `X` and integer `q`, the
actual reverse adjacent test map is \(b_{X,q}:D_{q+1}(X)\to D_q(X)\). Its component
at `q+1` is `id_X` and every other component is zero. Both identity differentials
therefore satisfy the cochain equations. This compares consecutive coefficient
positions without changing the object `X`.

Source: constructed here from the explicit identity/zero components. -/
def identityDifferentialTestAdjacentMap (q : ℤ) (X : C) :
    identityDifferentialTestComplex (q + 1) X ⟶ identityDifferentialTestComplex q X := by
  let a (n : ℤ) : X ⟶ X := if n = q + 1 then 𝟙 X else 0
  refine { f := a, comm' := by
    rintro n _ rfl
    by_cases hn : n = q
    · subst n
      have hq : q ≠ q + 1 := fun h => integerAddOneNeSelf q h.symm
      simp [a, identityDifferentialTestComplex, hq]
    · by_cases hn' : n = q + 1
      · subst n
        simp [a, identityDifferentialTestComplex, integerAddOneNeSelf q,
          integerAddOneNeSelf (q + 1)]
      · simp [a, identityDifferentialTestComplex, hn, hn'] }

@[simp]
theorem identityDifferentialTestAdjacentMap_f_next (q : ℤ) (X : C) :
    (identityDifferentialTestAdjacentMap q X).f (q + 1) = 𝟙 X := by
  simp [identityDifferentialTestAdjacentMap]

end CochainComplex
