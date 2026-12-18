/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OperatorFamilyKernelLiftObstruction
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!
# An actual final common-kernel obstruction in a split integral row

The original row is ker(g)→ℤ²→ℤ for g(x,y)=y, which is genuinely split
short exact. Put the source and final operators equal to zero, and let the
middle operator B(x,y)=(y,0). These actual maps intertwine the original row.
Its final common kernel contains 1, but no middle common-kernel element maps
to 1. Thus the actual final-kernel lifting obstruction is nonzero and the
native quotient row is not exact, despite the original row being split.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.IntegralOperatorFamilyRowObstruction

/-- **The original middle module is the integral pair ℤ².**
Let M=Fin2→ℤ with native ℤ-module structure. The original row uses its
second-coordinate map g:M→ℤ, not an expected kernel or quotient model.

Source: derived here.
-/
abbrev M := Fin 2 → ℤ

/-- **The actual original epimorphism reads the second integral coordinate.**
For x∈M, g(x)=x₁. Native linear-map laws follow from coordinatewise
addition and scalar multiplication; the original domain and target are unchanged.

Source: derived here.
-/
def g : M →ₗ[ℤ] ℤ where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The original second-coordinate map is surjective.**
For z∈ℤ, the original pair (0,z) maps to z. This actual witness earns
native short exactness of ker(g)→M→ℤ without a split-row outcome premise.

Source: derived here.
-/
theorem g_surjective : Function.Surjective g := by
  intro z
  exact ⟨![0,z], rfl⟩

/-- **The original row is the native kernel row of the actual epimorphism g.**
Use LinearMap.shortComplexKer g, so its first map is the actual kernel subtype
and its last map is the original coordinate projection. The row has no
replacement kernel or expected exactness embedded in its definition.

Source: derived here.
-/
abbrev S : ShortComplex (ModuleCat.{0} ℤ) := g.shortComplexKer

/-- **The original integral kernel row is genuinely short exact.**
The actual original g-surjectivity witness gives native
LinearMap.shortExact_shortComplexKer. Its injection and middle exactness
are the original kernel inclusion facts, not supplied expected outcomes.

Source: derived here.
-/
theorem hS : S.ShortExact := LinearMap.shortExact_shortComplexKer g_surjective

/-- **The actual middle coefficient shears the final coordinate into the kernel coordinate.**
For x=(x₀,x₁), B(x)=(x₁,0). It is an original ℤ-linear endomorphism of M.
The final original quotient g kills B(x), and B kills the original ker(g) inclusion.

Source: derived here.
-/
def B : Module.End ℤ M where
  toFun x := ![x 1,0]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> simp

/-- **The original source/final operator families are zero and the middle family is B.**
For the singleton Unit index, a(*)=0 on ker(g), b(*)=B on M and c(*)=0
on ℤ. These are actual original coefficient maps with no common-kernel
model assumed; the source and final zero kernels are derived by native membership.

Source: derived here.
-/
def a : Unit → Module.End ℤ S.X₁ := fun _ => 0

def b : Unit → Module.End ℤ S.X₂ := fun _ => B

def c : Unit → Module.End ℤ S.X₃ := fun _ => 0

/-- **The actual original first operator square commutes.**
For the original kernel inclusion f, f∘a(*)=B∘f: every ker(g) element
has second coordinate zero, so B kills its actual included pair. The operator
intertwining uses the original row and no expected kernel invariance premise.

Source: derived here.
-/
theorem first_square (k : Unit) : S.f.hom.comp (a k) = (b k).comp S.f.hom := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i
  · exact x.property.symm
  · rfl

/-- **The actual original last operator square commutes.**
For g(x,y)=y and c(*)=0, g∘B=c∘g because the second coordinate of B is
zero. This actual original square makes the middle common kernel compatible
with the final one without assuming final-kernel surjectivity.

Source: derived here.
-/
theorem last_square (k : Unit) : S.g.hom.comp (b k) = (c k).comp S.g.hom := by
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual final integral class one lies in the original final common kernel.**
The final operator c(*)=0 kills 1∈ℤ, so the native simultaneous-kernel
membership holds for that same original final class. No lifting conclusion is assumed.

Source: derived here.
-/
def finalOne : ⨅ l, (c l).ker := ⟨1, by
  rw [Submodule.mem_iInf]
  intro l
  rfl⟩

/-- **The original final class one has no actual middle common-kernel lift.**
If x∈⋂ker b, its B(x) first coordinate is zero, hence x₁=0. The original
last map is g(x)=x₁, so it cannot equal 1. This is a structural failure of
final common-kernel surjectivity in an otherwise split original short exact row.

Source: derived here.
-/
theorem finalOne_no_middle_kernel_lift :
    ¬ ∃ x : S.X₂, x ∈ (⨅ k, (b k).ker) ∧ S.g x = (1 : ℤ) := by
  rintro ⟨x, hx, hg⟩
  rw [Submodule.mem_iInf] at hx
  have hb : B x = 0 := hx ()
  have h0 : x 1 = 0 := congrFun hb 0
  change x 1 = 1 at hg
  omega

/-- **The actual native final-kernel obstruction of one is nonzero.**
For the original short exact S and actual a,b,c with both original operator
squares, the canonical obstruction quotient class of finalOne is zero iff it
has a middle common-kernel lift. The actual contradiction above proves its
nonzero value without a supplied connecting-map or quotient model premise.

Source: derived here.
-/
theorem finalOne_obstruction_nonzero :
    operatorFamilyKernelLiftObstruction a b c id id first_square last_square finalOne ≠ 0 := by
  intro hz
  exact finalOne_no_middle_kernel_lift
    ((operatorFamilyKernelLiftObstruction_eq_zero_iff a b c id id
      first_square last_square finalOne).mp hz)

/-- **The original compatible quotient row is not exact in the middle.**
For the actual S,a,b,c, final common-kernel image misses 1. Native quotient-row
exactness would force g(⋂ker b)=⋂ker c by the original structural condition
theorem, hence provide the impossible lift. No abstract counterexample row is substituted.

Source: derived here.
-/
theorem original_operator_quotient_row_not_exact :
    ¬ (compatibleQuotientRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
      (operatorFamilyRow_kernel_compatible a b c id id first_square last_square).1
      (operatorFamilyRow_kernel_compatible a b c id id first_square last_square).2).Exact := by
  intro he
  have hi := compatibleQuotientRow_image_of_exact hS _ _ _
    (operatorFamilyRow_kernel_compatible a b c id id first_square last_square).1
    (operatorFamilyRow_kernel_compatible a b c id id first_square last_square).2 he
  have hl := (operatorFamilyRow_last_kernel_image_iff_lift a b c id id
    first_square last_square).mp hi 1 finalOne.property
  exact finalOne_no_middle_kernel_lift hl

end MathlibExtTest.IntegralOperatorFamilyRowObstruction
