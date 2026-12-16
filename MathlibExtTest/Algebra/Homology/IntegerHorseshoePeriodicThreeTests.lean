/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeAugmentation
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerBoundaryFunctor
import Mathlib.Tactic

/-!
# A nonzero periodic integer complex and its actual horseshoe row

Every integer term is the integer module. The map from degree p+1 to p is
multiplication by three for even p, and zero for odd p. This is unbounded
in both directions. Actual normalized horseshoe choices retain nonzero
terms in every original degree and detect the differential at -1 to -2.
All characteristic equations use the original augmentation, without a
supplied comparison Iso or boundedness hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex.IntegerCartanEilenberg

namespace IntegerHorseshoePeriodicThreeTests

/-- **C.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential $A_{p+1}\to A_p$ equal
to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe bicomplex
and $u_p:Q_{p,0}\to A_p$ its augmentation. The ambient category is that of $\mathbb
Z$-modules.

Source: derived here. -/
abbrev C := ModuleCat.{0} ℤ

/-- **Object.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential $A_{p+1}\to A_p$
equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe
bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Every term of the periodic complex is the
integer module $\mathbb Z$.

Source: derived here. -/
abbrev integerObject : C := ModuleCat.of ℤ ℤ

/-- **Scalar Three.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential $A_{p+1}\to
A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe
bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The coefficient map is multiplication by
$3$ on $\mathbb Z$.

Source: derived here. -/
def scalarThree : integerObject ⟶ integerObject :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **Multiplication-by-three formula.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. This map sends $x$ to $3x$ for
every $x\in\mathbb Z$.

Source: derived here. -/
@[simp]
theorem scalarThree_apply (x : ℤ) : scalarThree.hom x = 3 * x := by
  simp [scalarThree]

/-- **Nonvanishing of multiplication by three.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$,
with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Multiplication by $3$ is a
nonzero endomorphism of $\mathbb Z$.

Source: derived here. -/
theorem scalarThree_ne_zero : scalarThree ≠ 0 := by
  intro h
  have w := congrArg (fun f : integerObject ⟶ integerObject => f.hom 1) h
  norm_num [scalarThree] at w

/-- **Nonzero integer module.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The integer module is a nonzero
object.

Source: derived here. -/
theorem integerObject_not_isZero : ¬ IsZero integerObject := by
  intro h
  have hS : Subsingleton ℤ := (ModuleCat.isZero_iff_subsingleton (M := integerObject)).1 h
  have w : (0 : ℤ) = 1 := hS.elim _ _
  norm_num at w

/-- **Differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential $A_{p+1}\to
A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe
bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The map from degree $p+1$ to $p$ is $3$
for even $p$ and $0$ for odd $p$.

Source: derived here. -/
def differential (p : ℤ) : integerObject ⟶ integerObject :=
  if p % 2 = 0 then scalarThree else 0

/-- **Differential comp.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Two consecutive differential
maps have zero composite.

Source: derived here. -/
theorem differential_comp (p : ℤ) : differential (p + 1) ≫ differential p = 0 := by
  by_cases h : p % 2 = 0
  · have h' : (p + 1) % 2 ≠ 0 := by omega
    simp [differential, h, h']
  · simp [differential, h]

/-- **Periodic Complex.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. These modules and maps form an
integer-indexed two-periodic chain complex.

Source: derived here. -/
def periodicComplex : ChainComplex C ℤ :=
  ChainComplex.of (fun _ => integerObject) differential differential_comp

/-- **Periodic Complex X.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Every integer term is
$A_p=\mathbb Z$.

Source: derived here. -/
@[simp]
theorem periodicComplex_X (p : ℤ) : periodicComplex.X p = integerObject := rfl

/-- **Differential of the periodic complex.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$,
with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The differential of the
constructed complex is the prescribed alternating map $d_{p+1,p}$.

Source: derived here. -/
@[simp]
theorem periodicComplex_d (p : ℤ) : periodicComplex.d (p + 1) p = differential p :=
  ChainComplex.of_d _ _ p

/-- **Even-degree differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. For even $p$, the map
$A_{p+1}\to A_p$ is multiplication by $3$.

Source: derived here. -/
theorem periodicComplex_d_even (p : ℤ) (h : p % 2 = 0) :
    periodicComplex.d (p + 1) p = scalarThree := by
  simp [periodicComplex_d, differential, h]

/-- **Odd-degree differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. For odd $p$, the map
$A_{p+1}\to A_p$ is zero.

Source: derived here. -/
theorem periodicComplex_d_odd (p : ℤ) (h : p % 2 ≠ 0) :
    periodicComplex.d (p + 1) p = 0 := by
  simp [periodicComplex_d, differential, h]

/-- **Nonzero terms in every integer degree.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Every integer
term $A_p$ is nonzero.

Source: derived here. -/
theorem periodicComplex_X_not_isZero (p : ℤ) : ¬ IsZero (periodicComplex.X p) :=
  integerObject_not_isZero

/-- **Failure of lower boundedness.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. There is no
$b\in\mathbb Z$ such that all $A_p$ with $p<b$ vanish.

Source: derived here. -/
theorem periodicComplex_unbounded_below :
    ¬ ∃ b : ℤ, ∀ p : ℤ, p < b → IsZero (periodicComplex.X p) := by
  rintro ⟨b, h⟩
  exact periodicComplex_X_not_isZero (b - 1) (h (b - 1) (by omega))

/-- **Failure of upper boundedness.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. There is no
$b\in\mathbb Z$ such that all $A_p$ with $b<p$ vanish.

Source: derived here. -/
theorem periodicComplex_unbounded_above :
    ¬ ∃ b : ℤ, ∀ p : ℤ, b < p → IsZero (periodicComplex.X p) := by
  rintro ⟨b, h⟩
  exact periodicComplex_X_not_isZero (b + 1) (h (b + 1) (by omega))

/-- **Chosen Data.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential $A_{p+1}\to
A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe
bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Choose normalized projective resolutions
of the boundaries and homology, and form both horseshoes.

Source: derived here. -/
def chosenData : Data periodicComplex := Data.ofNormalized periodicComplex

/-- **Chosen Bicomplex.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Extending these resolutions to
integer resolution degrees gives $Q$, with the complex degree first.

Source: derived here. -/
abbrev chosenBicomplex := chosenData.integerBicomplex

/-- **Chosen Augmentation.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The degree-zero maps give the
complex augmentation $u:Q_{\bullet,0}\to A$.

Source: derived here. -/
abbrev chosenAugmentation := chosenData.integerAugmentation

/-- **Epic augmentation.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The map $u_p$ is epic for every
integer $p$.

Source: derived here. -/
theorem chosenAugmentation_epi (p : ℤ) : Epi (chosenAugmentation.f p) := inferInstance

/-- **Nonzero degree-zero resolution terms.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The
resolution-degree-zero term $Q_{p,0}$ is nonzero for every $p$.

Source: derived here. -/
theorem chosen_row_zero_not_isZero (p : ℤ) :
    ¬ IsZero ((chosenBicomplex.X p).X 0) :=
  chosenData.row_zero_not_isZero p (periodicComplex_X_not_isZero p)

/-- **Nonzero augmentation reader.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The composite
$3u_p$ is nonzero for every $p$.

Source: derived here. -/
theorem chosen_row_zero_scalar_three_ne_zero (p : ℤ) :
    chosenAugmentation.f p ≫ scalarThree ≠ 0 :=
  chosenData.integerAugmentation_comp_ne_zero p scalarThree scalarThree_ne_zero

/-- **Augmentation differential square.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The augmentation satisfies
$u_q\circ d^Q_{p,q}=d^A_{p,q}\circ u_p$.

Source: derived here. -/
theorem chosen_original_square (p q : ℤ) :
    (chosenBicomplex.flip.X 0).d p q ≫ chosenAugmentation.f q =
      chosenAugmentation.f p ≫ periodicComplex.d p q :=
  chosenData.integerAugmentation_original_d p q

/-- **Nonzero even-target resolution differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb
Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. For even $p$, the
resolution-row map $Q_{p+1,0}\to Q_{p,0}$ is nonzero.

Source: derived here. -/
theorem chosen_even_d_ne_zero (p : ℤ) (h : p % 2 = 0) :
    (chosenBicomplex.flip.X 0).d (p + 1) p ≠ 0 := by
  apply chosenData.row_zero_d_ne_zero
  simpa only [periodicComplex_d_even p h] using scalarThree_ne_zero

/-- **Differential at negative degrees.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to
A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized horseshoe
bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The differential $A_{-1}\to A_{-2}$ is
multiplication by $3$.

Source: derived here. -/
theorem original_negative_d : periodicComplex.d (-1) (-2) = scalarThree := by
  simpa using periodicComplex_d_even (-2) (by norm_num)

/-- **Vanishing next negative differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$,
with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The next differential
$A_{-2}\to A_{-3}$ is zero.

Source: derived here. -/
theorem original_next_negative_d : periodicComplex.d (-2) (-3) = 0 := by
  simpa using periodicComplex_d_odd (-3) (by norm_num)

/-- **Nonzero negative resolution differential.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$,
with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The
resolution-row map $Q_{-1,0}\to Q_{-2,0}$ is nonzero.

Source: derived here. -/
theorem chosen_negative_d_ne_zero :
    (chosenBicomplex.flip.X 0).d (-1) (-2) ≠ 0 := by
  simpa using chosen_even_d_ne_zero (-2) (by norm_num)

/-- **Negative-degree augmentation square.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The negative-degree square
satisfies $u_{-2}\circ d^Q_{-1,-2}=3u_{-1}$.

Source: derived here. -/
theorem chosen_negative_square :
    (chosenBicomplex.flip.X 0).d (-1) (-2) ≫ chosenAugmentation.f (-2) =
      chosenAugmentation.f (-1) ≫ scalarThree := by
  simpa only [original_negative_d] using chosen_original_square (-1) (-2)

/-- **Nonvanishing of the negative-degree square.** Let $A_p=\mathbb Z$ for every $p\in\mathbb
Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The common map
in this negative-degree augmentation square is nonzero.

Source: derived here. -/
theorem chosen_negative_square_ne_zero :
    (chosenBicomplex.flip.X 0).d (-1) (-2) ≫ chosenAugmentation.f (-2) ≠ 0 := by
  rw [chosen_negative_square]
  exact chosen_row_zero_scalar_three_ne_zero (-1)

/-- **Vanishing negative resolution terms.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Every term
$Q_{p,r}$ with $r<0$ is zero.

Source: derived here. -/
theorem chosen_resolution_negative_isZero (p r : ℤ) (h : r < 0) :
    IsZero ((chosenBicomplex.X p).X r) :=
  chosenData.integerBicomplex_negative p r h

/-- **Projective bicomplex terms.** Let $A_p=\mathbb Z$ for every $p\in\mathbb Z$, with differential
$A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the zero-normalized
horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. Every term $Q_{p,r}$ is
projective.

Source: derived here. -/
theorem chosen_projective (p r : ℤ) : Projective ((chosenBicomplex.X p).X r) :=
  chosenData.integerBicomplex_projective p r

/-- **Vanishing incoming augmentation composite.** Let $A_p=\mathbb Z$ for every $p\in\mathbb
Z$, with
differential $A_{p+1}\to A_p$ equal to $3$ for even $p$ and $0$ for odd $p$. Let $Q$ be the
zero-normalized horseshoe bicomplex and $u_p:Q_{p,0}\to A_p$ its augmentation. The incoming
resolution differential is killed by the augmentation.

Source: derived here. -/
theorem chosen_vertical_augmentation_zero (p : ℤ) :
    (chosenBicomplex.X p).d 1 0 ≫ chosenAugmentation.f p = 0 :=
  chosenData.integerAugmentation_vertical_zero p

example : scalarThree.hom 1 = 3 := by norm_num
example : scalarThree.hom (-2) = -6 := by norm_num
example : periodicComplex.d 1 0 = scalarThree := by
  simpa using periodicComplex_d_even 0 (by norm_num)
example : periodicComplex.d 0 (-1) = 0 := by
  simpa using periodicComplex_d_odd (-1) (by norm_num)
example : periodicComplex.d (-1) (-2) = scalarThree := original_negative_d
example : periodicComplex.d (-2) (-3) = 0 := original_next_negative_d
example : ¬ IsZero ((chosenBicomplex.X (-2)).X 0) := chosen_row_zero_not_isZero (-2)
example : IsZero ((chosenBicomplex.X (-2)).X (-1)) :=
  chosen_resolution_negative_isZero (-2) (-1) (by norm_num)
example : chosenAugmentation.f (-1) ≫ scalarThree ≠ 0 :=
  chosen_row_zero_scalar_three_ne_zero (-1)
example : (chosenBicomplex.flip.X 0).d (-1) (-2) ≠ 0 := chosen_negative_d_ne_zero

end IntegerHorseshoePeriodicThreeTests
