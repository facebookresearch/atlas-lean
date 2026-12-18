/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import MathlibExt.LinearAlgebra.TensorProduct.Balanced

/-!
# Balanced products of based binary complexes

View each input as the direct sum of its chain groups, with a degree on each basis vector.
The construction uses group-algebra linearity, not freeness of the action on the bases.

## References

* [N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*
  (§IV.C and §IV.D.1, pp. 14–15)][finiteGroupBalancedProduct2021v3].
-/

@[expose] public noncomputable section

namespace Cslib.CodingTheory

open MulOpposite TensorProduct
open scoped MonoidAlgebra TensorProduct

local notation "𝔽₂" => ZMod 2

/-- Over the binary field, balancing by group elements generates all the relations for
balancing a right and a left module over the group algebra. No finiteness is needed.

Source: [N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*
(§IV.C, p. 14)][finiteGroupBalancedProduct2021v3]. The equality of spans for arbitrary groups
is derived here. -/
theorem balanceRelations_eq_group_span (G : Type*) [Group G]
    (A B : Type*) [AddCommGroup A] [AddCommGroup B] [Module 𝔽₂ A] [Module 𝔽₂ B]
    [Module 𝔽₂[G]ᵐᵒᵖ A] [Module 𝔽₂[G] B] :
    let ι := MonoidAlgebra.of 𝔽₂ G
    balanceRelations 𝔽₂ 𝔽₂[G] A B =
      Submodule.span 𝔽₂ {z | ∃ (g : G) (u : A) (v : B),
        z = (op (ι g) • u) ⊗ₜ[𝔽₂] v - u ⊗ₜ[𝔽₂] (ι g • v)} := by
  intro ι
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, u, v, rfl⟩
    induction r using MonoidAlgebra.induction_on with
    | of g => exact Submodule.subset_span ⟨g, u, v, rfl⟩
    | add r s hr hs =>
      rw [op_add, add_smul, add_smul, add_tmul, tmul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hr hs
    | smul c r hr =>
      have binary : ∀ t : 𝔽₂, t = 0 ∨ t = 1 := by decide
      rcases binary c with rfl | rfl
      · simp
      · rwa [one_smul]
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, u, v, rfl⟩
    exact Submodule.subset_span ⟨ι g, u, v, rfl⟩

/-- **Balanced product of based binary complexes.** Given a right and a left complex over
$\mathbb F_2[G]$, use the tensor product over the group algebra, i.e. the binary tensor
product modulo the span of $ar\otimes b-a\otimes rb$ for group-algebra elements $r$.
Both input differentials square to zero and decrease the assigned integer basis degrees
by one. The degree-$n$ piece is spanned by classes of pairs of basis vectors whose degrees
sum to $n$. The differential sends $[u,v]$ to $[d_A u,v]+[u,d_B v]$, squares to zero and
maps each piece into the preceding one. The construction works for any group and does not
require a free action on basis indices.

Source: [N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*
(§IV.C and §IV.D.1, pp. 14–15)][finiteGroupBalancedProduct2021v3]. The extension to arbitrary
groups and the degree and square-zero verifications are derived here. -/
def balancedProductOfChainComplexes (G : Type*) [Group G]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module 𝔽₂ A] [Module 𝔽₂ B]
    [Module 𝔽₂[G]ᵐᵒᵖ A] [Module 𝔽₂[G] B]
    {X Y : Type*} (a : Module.Basis X 𝔽₂ A) (b : Module.Basis Y 𝔽₂ B)
    (p : X → ℤ) (q : Y → ℤ) (dA : Module.End 𝔽₂[G]ᵐᵒᵖ A) (dB : Module.End 𝔽₂[G] B)
    (hA : dA.comp dA = 0) (hB : dB.comp dB = 0)
    (hp : ∀ x x', a.repr (dA (a x)) x' ≠ 0 → p x' = p x - 1)
    (hq : ∀ y y', b.repr (dB (b y)) y' ≠ 0 → q y' = q y - 1) :
    let T := Balanced 𝔽₂ 𝔽₂[G] A B
    let pair := Balanced.mk 𝔽₂ 𝔽₂[G] A B
    { c : (ℤ → Submodule 𝔽₂ T) × Module.End 𝔽₂ T //
      c.2.comp c.2 = 0 ∧ (∀ n, c.1 n ≤ (c.1 (n - 1)).comap c.2) ∧
      ∀ u v, c.2 (pair u v) = pair (dA u) v + pair u (dB v) } := by
  let T := Balanced 𝔽₂ 𝔽₂[G] A B
  let pair := Balanced.mk 𝔽₂ 𝔽₂[G] A B
  let piece := fun n : ℤ => Submodule.span 𝔽₂
    {t : T | ∃ x y, p x + q y = n ∧ t = pair (a x) (b y)}
  let d : Module.End 𝔽₂ T :=
    Balanced.map (R := 𝔽₂[G]) (dA.toAddMonoidHom.toZModLinearMap 2) LinearMap.id
      (fun r u => dA.map_smul (op r) u) (fun _ _ => rfl) +
    Balanced.map (R := 𝔽₂[G]) LinearMap.id (dB.toAddMonoidHom.toZModLinearMap 2)
      (fun _ _ => rfl) (fun r v => dB.map_smul r v)
  have hd (u : A) (v : B) : d (pair u v) = pair (dA u) v + pair u (dB v) := rfl
  refine ⟨(piece, d), ?_, ?_, hd⟩
  · change d.comp d = 0
    apply Balanced.hom_ext (k := 𝔽₂) (R := 𝔽₂[G]) (M := A) (N := B)
    intro u v
    change d (d (pair u v)) = 0
    have hu : dA (dA u) = 0 := LinearMap.congr_fun hA u
    have hv : dB (dB v) = 0 := LinearMap.congr_fun hB v
    rw [hd, map_add, hd, hd, hu, hv, map_zero, LinearMap.zero_apply, map_zero,
      zero_add, add_zero, ZModModule.add_self]
  · intro n
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl, rfl⟩
    change d (pair (a x) (b y)) ∈ piece (p x + q y - 1)
    rw [hd]
    apply Submodule.add_mem
    · rw [← a.linearCombination_repr (dA (a x)), Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, y, ?_, rfl⟩)
      rw [hp x i (Finsupp.mem_support_iff.mp hi)]
      omega
    · rw [← b.linearCombination_repr (dB (b y)), Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, i, ?_, rfl⟩)
      rw [hq y i (Finsupp.mem_support_iff.mp hi)]
      omega

end Cslib.CodingTheory
