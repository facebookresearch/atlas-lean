/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AcyclicPresentation.Polygon
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Module

/-!
# The acyclic integral cellular presentation

Compute the degree-two boundary by abelianizing the very same words that label the polygon
rims. Its inverse is integral, so the reduction is acyclic even with arbitrary constant
abelian coefficients, not only over a field.
-/

@[expose] public noncomputable section

namespace AcyclicPresentation.Cellular

open CategoryTheory Limits HomologicalComplex

abbrev row (x : Bool) : Bool → ℤ := Pi.single x 1

def exponent (w : W) : Bool → ℤ :=
  (FreeGroup.lift (fun i => Multiplicative.ofAdd (row i)) w).toAdd

lemma exponent_rel (r : Bool) : exponent (rel r) =
    if r then (fun i => if i then 1 else -2) else (fun i => if i then -3 else 5) := by
  cases r <;> funext i <;> cases i <;> simp [rel, exponent, a, b, row]

variable (M : Type*) [AddCommGroup M]
abbrev Pair := Bool → M

/-- **The boundary columns of the acyclic presentation.** For any abelian coefficient group,
the two columns of the polygon boundary are the exponent sums of the words $a^5b^{-3}$ and
$b^3(ab)^{-2}$. They send the pair $(x,y)$ of oriented face coefficients to
$(5x-2y,-3x+y)$ in the two marked edges.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the integer matrix.
The action with arbitrary abelian coefficients is derived here. -/
def boundary : Pair M →ₗ[ℤ] Pair M := LinearMap.pi fun i =>
  (exponent (rel false) i) • LinearMap.proj false + (exponent (rel true) i) • LinearMap.proj true

lemma boundary_apply (x : Pair M) : boundary M x false = 5 • x false - 2 • x true ∧
    boundary M x true = x true - 3 • x false := by
  constructor <;> simp [boundary, exponent_rel] <;> abel

def inverse : Pair M →ₗ[ℤ] Pair M := LinearMap.pi fun i =>
  if i then (-3 : ℤ) • LinearMap.proj false - 5 • LinearMap.proj true
  else -LinearMap.proj false - 2 • LinearMap.proj true

/-- **Unique filling of an integral edge chain.** In the reduced cellular presentation of
the two polygons the boundary from faces to edges is an isomorphism with any constant
abelian coefficient group. Thus an edge chain has one and only one filling by face chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the integral isomorphism.
The coefficient-group version and explicit inverse are derived here. -/
def filling : Pair M ≃ₗ[ℤ] Pair M := LinearEquiv.ofLinearMap (boundary M) (inverse M) (by
  apply LinearMap.ext; intro x; funext i; cases i
  · change boundary M (inverse M x) false = _; rw [(boundary_apply ..).1]; simp [inverse]; abel
  · change boundary M (inverse M x) true = _; rw [(boundary_apply ..).2]; simp [inverse]; abel)
  (by apply LinearMap.ext; intro x; funext i; cases i <;>
        simp [inverse, (boundary_apply M x).1, (boundary_apply M x).2] <;> abel)

lemma filling_read (x : Pair M) : (filling M).symm x false = -x false - 2 • x true ∧
    (filling M).symm x true = (-3 : ℤ) • x false - 5 • x true := ⟨rfl, rfl⟩

abbrev term : ℕ → ModuleCat ℤ
  | 1 | 2 => ModuleCat.of ℤ (Pair M)
  | 0 | _ + 3 => ModuleCat.of ℤ (Fin 0 → M)

abbrev diff : (i : ℕ) → term M (i + 1) ⟶ term M i
  | 1 => ModuleCat.ofHom (boundary M)
  | 0 | _ + 2 => 0

abbrev reduced : ChainComplex (ModuleCat ℤ) ℕ := ChainComplex.of (term M) (diff M) fun i => by
  match i with
  | 0 => exact comp_zero
  | 1 | _ + 2 => exact zero_comp

lemma reduced_d (i : ℕ) : (reduced M).d (i+1) i = diff M i := ChainComplex.of_d ..

/-- **Reduced cellular acyclicity of the two-relator example.** For any abelian group of
constant coefficients, the reduced two-polygon cellular complex has zero homology in every
degree. The vertex has been removed by the ordinary degree-zero augmentation; the only two
remaining chain groups are those on the oriented edges and the oriented faces.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for reduced integral acyclicity.
The arbitrary constant coefficients follow here from the integral inverse. -/
theorem acyclic (n : ℕ) : IsZero ((reduced M).homology n) := by
  apply ExactAt.isZero_homology
  match n with
  | 0 | _ + 3 => apply ExactAt.of_isZero; exact ModuleCat.isZero_iff_subsingleton.mpr
                    (inferInstanceAs (Subsingleton (Fin 0 → M)))
  | 1 => rw [(reduced M).exactAt_iff' 2 1 0 (ChainComplex.prev ..) (ChainComplex.next_nat_succ 0),
           ShortComplex.moduleCat_exact_iff]
         intro x _; obtain ⟨y,hy⟩ := (filling M).surjective x
         refine ⟨y, ?_⟩; change (reduced M).d 2 1 y = x; rw [reduced_d]; exact hy
  | 2 => rw [(reduced M).exactAt_iff' 3 2 1 (ChainComplex.prev ..) (ChainComplex.next_nat_succ 1),
           ShortComplex.moduleCat_exact_iff]
         intro x hx; have he : x = 0 := (filling M).injective (by
           change (reduced M).d 2 1 x = _ at hx; rw [reduced_d] at hx
           exact hx.trans (map_zero _).symm)
         subst x; exact ⟨0, map_zero _⟩

end AcyclicPresentation.Cellular
