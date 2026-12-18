/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseFunctorCoefficients

/-!
# Actual identity-edge tests for arbitrary complex shapes

A chosen nonloop edge supports one identity differential while every term remains the
chosen object. Two original maps compare the endpoint coefficients with constant tests.
An actual map to any complex selects its source component; a sink has a constant test.

These constructions use only zero morphisms, the actual shape edge, and distinct endpoints.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC

namespace HomologicalComplex

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- Let `C` be a category with zero morphisms, `c : ComplexShape ι`, and choose an actual
edge `hij : c.Rel i j` with distinct endpoints `i ≠ j`. For `X : C`, the actual complex
has every term `X`, differential `id_X` at `(i,j)`, and zero elsewhere. Its shape is
the supplied one; two consecutive identity differentials would force `i=j`.

Source: constructed here from the native complex record and actual edge data. -/
def identityEdgeTestComplex (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) : HomologicalComplex C c := by
  classical
  refine
    { X := fun _ => X
      d := fun p q => if p = i ∧ q = j then 𝟙 X else 0
      shape := ?_
      d_comp_d' := ?_ }
  · intro p q hpq
    by_cases h : p = i ∧ q = j
    · rcases h with ⟨hp, hq⟩
      subst p
      subst q
      exact (hpq hij).elim
    · simp [h]
  · intro p q r
    by_cases h : p = i ∧ q = j
    · rcases h with ⟨hp, hq⟩
      subst p
      subst q
      have h' : ¬ (j = i ∧ r = j) := by
        rintro ⟨hji, hr⟩
        exact hne hji.symm
      simp [h']
    · simp [h]

@[simp]
theorem identityEdgeTestComplex_X (c : ComplexShape ι) (i j p : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    (identityEdgeTestComplex c i j hij hne X).X p = X := rfl

@[simp]
theorem identityEdgeTestComplex_d_edge (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    (identityEdgeTestComplex c i j hij hne X).d i j = 𝟙 X := by
  classical
  simp [identityEdgeTestComplex]

/-- For a category `C` with zero morphisms, an actual nonloop edge `i→j` of `c`, and
`X : C`, the original start map is
\(s_X:T_{i,j}(X)\to Z_c(X)\). Its component at `i` is `id_X` and every other
component is zero. The target has all terms `X` and zero differential, and the source
identity differential is killed by the zero component at `j`.

Source: constructed here from explicit native complex-map fields. -/
def identityEdgeTestStartMap (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    identityEdgeTestComplex c i j hij hne X ⟶ constantZeroDifferential c X := by
  classical
  let l (p : ι) : X ⟶ X := if p = i then 𝟙 X else 0
  exact
    { f := l
      comm' := by
        intro p q hpq
        by_cases h : p = i ∧ q = j
        · rcases h with ⟨hp, hq⟩
          subst p
          subst q
          have hji : j ≠ i := fun h => hne h.symm
          simp [l, identityEdgeTestComplex, constantZeroDifferential, hji]
        · simp [l, identityEdgeTestComplex, constantZeroDifferential, h] }

/-- For the same category, shape, actual nonloop edge and object `X`, the original end
map is \(t_X:Z_c(X)\to T_{i,j}(X)\). Its component at `j` is `id_X` and every other
component is zero. The target identity differential is killed by the zero source
component at `i`.

Source: constructed here from explicit native complex-map fields. -/
def identityEdgeTestEndMap (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    constantZeroDifferential c X ⟶ identityEdgeTestComplex c i j hij hne X := by
  classical
  let l (p : ι) : X ⟶ X := if p = j then 𝟙 X else 0
  exact
    { f := l
      comm' := by
        intro p q hpq
        by_cases h : p = i ∧ q = j
        · rcases h with ⟨hp, hq⟩
          subst p
          subst q
          simp [l, identityEdgeTestComplex, constantZeroDifferential, hne]
        · simp [l, identityEdgeTestComplex, constantZeroDifferential, h] }

@[simp]
theorem identityEdgeTestStartMap_f_start (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    (identityEdgeTestStartMap c i j hij hne X).f i = 𝟙 X := by
  classical
  simp [identityEdgeTestStartMap]

@[simp]
theorem identityEdgeTestEndMap_f_end (c : ComplexShape ι) (i j : ι)
    (hij : c.Rel i j) (hne : i ≠ j) (X : C) :
    (identityEdgeTestEndMap c i j hij hne X).f j = 𝟙 X := by
  classical
  simp [identityEdgeTestEndMap]

/-- Let `C` have zero morphisms and `K : HomologicalComplex C c` be arbitrary. For an
actual nonloop edge `i→j`, the constructed map
\(e_{K,i,j}:T_{i,j}(K^i)\to K\) has component `id` at `i`, component `K.d i j` at
`j`, and zero elsewhere. Native uniqueness of the successor handles the first row;
the actual differential-square equation of `K` handles the second.

Source: constructed here using native shape uniqueness and complex morphism fields. -/
def identityEdgeTestToComplex (c : ComplexShape ι) (K : HomologicalComplex C c)
    (i j : ι) (hij : c.Rel i j) (hne : i ≠ j) :
    identityEdgeTestComplex c i j hij hne (K.X i) ⟶ K := by
  classical
  let l (p : ι) : K.X i ⟶ K.X p :=
    if hp : p = i then eqToHom (by rw [hp])
    else if p = j then K.d i p else 0
  exact
    { f := l
      comm' := by
        intro p q hpq
        by_cases hp : p = i
        · subst p
          have hq : q = j := c.next_eq hpq hij
          subst q
          have hji : j ≠ i := fun h => hne h.symm
          simp [l, identityEdgeTestComplex, hji]
        · by_cases hpj : p = j
          · subst p
            simpa [l, identityEdgeTestComplex, hp] using K.d_comp_d i j q
          · simp [l, identityEdgeTestComplex, hp, hpj] }

@[simp]
theorem identityEdgeTestToComplex_f_start (c : ComplexShape ι) (K : HomologicalComplex C c)
    (i j : ι) (hij : c.Rel i j) (hne : i ≠ j) :
    (identityEdgeTestToComplex c K i j hij hne).f i = 𝟙 (K.X i) := by
  classical
  simp [identityEdgeTestToComplex]

/-- In a category `C` with zero morphisms, for `K : HomologicalComplex C c` and an actual
sink `i` satisfying `∀j, ¬ c.Rel i j`, the constant test has a constructed map
\(e_{K,i}:Z_c(K^i)\to K\) with component `id` at `i` and zero elsewhere. Every shape
edge out of `i` is excluded by the supplied sink condition.

Source: constructed here from the actual sink condition and native complex-map fields. -/
def noOutgoingTestToComplex (c : ComplexShape ι) (K : HomologicalComplex C c)
    (i : ι) (hout : ∀ j, ¬ c.Rel i j) : constantZeroDifferential c (K.X i) ⟶ K := by
  classical
  let l (p : ι) : K.X i ⟶ K.X p := if hp : p = i then eqToHom (by rw [hp]) else 0
  exact
    { f := l
      comm' := by
        intro p q hpq
        by_cases hp : p = i
        · subst p
          exact ((hout q) hpq).elim
        · simp [l, constantZeroDifferential, hp] }

@[simp]
theorem noOutgoingTestToComplex_f_self (c : ComplexShape ι) (K : HomologicalComplex C c)
    (i : ι) (hout : ∀ j, ¬ c.Rel i j) :
    (noOutgoingTestToComplex c K i hout).f i = 𝟙 (K.X i) := by
  classical
  simp [noOutgoingTestToComplex]

end HomologicalComplex
