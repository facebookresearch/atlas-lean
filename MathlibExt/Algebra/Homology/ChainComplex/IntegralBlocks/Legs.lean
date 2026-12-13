/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Tactic

/-!
# The two-term block entering each cycles object
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks
variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ)

abbrev incoming (n : ℕ) := Abelian.image (K.d (n + 1) n)
abbrev edge (n : ℕ) := boundaryCyclesMap K (n + 1) n
lemma step (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
abbrev block (n : ℕ) := double (edge K n) (step n)
abbrev upper (n : ℕ) := doubleXIso₀ (edge K n) (step n)
abbrev lower (n : ℕ) := doubleXIso₁ (edge K n) (step n) (by omega)

variable (s : ∀ n : ℕ, (cyclesImageSequence K (n + 1) n).Splitting)

private lemma section_d (n : ℕ) : (s n).s ≫ K.d (n + 1) n = edge K n ≫ K.iCycles n := by
  let d := K.d (n + 1) n
  let u : Abelian.image d ⟶ K.X (n + 1) := (s n).s
  have hu : u ≫ Abelian.factorThruImage d = 𝟙 _ := (s n).s_g
  rw [boundaryCyclesMap_i]
  change u ≫ d = Abelian.image.ι d
  exact (congrArg (u ≫ ·) (Abelian.image.fac d).symm).trans
    ((Category.assoc u (Abelian.factorThruImage d) (Abelian.image.ι d)).symm.trans
      ((congrArg (· ≫ Abelian.image.ι d) hu).trans (Category.id_comp _)))

/-- **An adjacent two-term block maps into the original chain complex.**
Let $C$ be a nonnegatively graded chain complex in an abelian category. Write $Z_n$ for
its cycles and $B_n$ for the image of $d_{n+1}:C_{n+1}\to C_n$. Choose splittings of the
sequences $0\to Z_{n+1}\to C_{n+1}\to B_n\to0$. For each $n$ there is a chain map
from $B_n\hookrightarrow Z_n$ in degrees $n+1,n$ to $C$: its upper component is the
chosen section $B_n\to C_{n+1}$, and its lower component is the inclusion $Z_n\to C_n$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(a), printed p. 159, for complexes of free abelian groups. The construction
with chosen splittings in any abelian category is derived here. -/
def leg (n : ℕ) : block K n ⟶ K :=
  mkHomFromDouble (step n) (by omega) (s n).s (K.iCycles n) (section_d K s n)
    (fun j _ => K.iCycles_d n j)

lemma leg_upper (n : ℕ) : (leg K s n).f (n + 1) = (upper K n).hom ≫ (s n).s :=
  mkHomFromDouble_f₀ ..

lemma leg_lower (n : ℕ) : (leg K s n).f n = (lower K n).hom ≫ K.iCycles n :=
  mkHomFromDouble_f₁ ..

lemma away (n j : ℕ) (hu : j ≠ n + 1) (hl : j ≠ n) : IsZero ((block K n).X j) :=
  isZero_double_X (edge K n) (step n) j hu hl

lemma block_d (n : ℕ) : (block K n).d (n + 1) n =
    (upper K n).hom ≫ edge K n ≫ (lower K n).inv := double_d ..

end ChainComplex.AdjacentBlocks
