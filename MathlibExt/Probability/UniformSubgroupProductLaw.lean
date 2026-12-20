/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uniform subgroup products as finite sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical distance and its event
test. The ordered subgroup convolution law and exact support deficit are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UniformSubgroupProductLaw
open Finset
variable {G : Type*} [Group G]

/-- **Product multiplicity.** Count the ways an ordered pair of independent subgroup
inputs can multiply to a specified element. This is a raw count; the uniform product law
is obtained by dividing by the product of the subgroup sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. The source compares finite probability laws. Here
subgroup multiplication supplies the deterministic output map. -/
noncomputable def ways (H K : Subgroup G) (g : G) := Nat.card {p : H × K // (p.1:G)*p.2=g}

open Classical in
/-- **Every reachable product has the same number of representations.** In a
group with finite subgroups $H,K$, each product $hk$ has exactly $|H∩K|$ representations, and any
other group element has none. No normality or commutativity is needed. Indeed, relative to
a fixed representation, each other one moves an intersection element from the right factor
into the left while preserving their product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. The book gives general statistical-distance tools.
This exact ordered product fiber is a group counting derivation. -/
theorem fiber (H K : Subgroup G) (g : G) :
    ways H K g = if ∃ a : H, ∃ b : K, (a:G)*b=g then Nat.card (H ⊓ K : Subgroup G) else 0 := by
  classical
  unfold ways; split_ifs with yes
  · obtain ⟨a,b,rfl⟩ := yes
    let T := {p : H × K // (p.1:G)*p.2=(a:G)*b}
    have transport (p : T) : (a:G)⁻¹*p.val.1=(b:G)*(p.val.2:G)⁻¹ := by
      have e := p.property; calc
        _ = (a:G)⁻¹ * ((p.val.1:G)*p.val.2) * (p.val.2:G)⁻¹ := by group
        _ = _ := by rw [e]; group
    let e : T ≃ (H ⊓ K : Subgroup G) := {
      toFun := fun p ↦ ⟨(a:G)⁻¹*p.val.1,H.mul_mem (H.inv_mem a.property) p.val.1.property,
        transport p ▸ K.mul_mem b.property (K.inv_mem p.val.2.property)⟩
      invFun := fun c ↦ ⟨(⟨(a:G)*c,H.mul_mem a.property c.property.1⟩,
        ⟨(c:G)⁻¹*b,K.mul_mem (K.inv_mem c.property.2) b.property⟩),by simp [mul_assoc]⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · simp
        · change ((a:G)⁻¹*p.val.1)⁻¹*b=p.val.2; rw [transport]; group
      right_inv := fun c ↦ by apply Subtype.ext; simp }
    exact Nat.card_congr e
  · have empty : IsEmpty {p : H × K // (p.1:G)*p.2=g} := ⟨fun p ↦ yes ⟨_,_,p.property⟩⟩
    simp

open Classical in
/-- **Support deficit and commutation of the two noise laws.** Multiplying independent
uniform subgroup elements gives the uniform distribution on the product support. Its total
variation from uniform on the finite ambient group is one minus the density of that support.
Reversing the order preserves the entire law iff the two ordered supports coincide. This
need not hold for subgroups that do not permute, although their intersections have equal size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan identifies variation with half the sum of
absolute discrepancies. The ordered subgroup comparison and support deficit are derived here. -/
theorem law [Fintype G] (H K : Subgroup G) :
    let U := univ.filter (fun g : G ↦ ∃ a : H, ∃ b : K, (a:G)*b=g)
    let V := univ.filter (fun g : G ↦ ∃ b : K, ∃ a : H, (b:G)*a=g)
    let h : ℝ := Nat.card (H ⊓ K : Subgroup G); let q : ℝ := Fintype.card G
    (∀ g, (ways H K g:ℝ) = if g ∈ U then h else 0) ∧
      (∀ g, (ways H K g:ℝ)/(Nat.card H*Nat.card K) = if g ∈ U then (1:ℝ)/U.card else 0) ∧
      (∑ g : G, |(ways H K g:ℝ)/(Nat.card H*Nat.card K)-1/q|)/2 = 1-U.card/q ∧
      ((∀ g, ways H K g=ways K H g) ↔ U=V) := by
  classical
  intro U V h q
  have ne : U.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,1,1,by simp⟩⟩
  have pos : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have qp : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := G)
  have le : (U.card:ℝ) ≤ q := by dsimp [q]; exact_mod_cast card_le_univ U
  have ip : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
  have lawHK g : ways H K g=if g ∈ U then Nat.card (H ⊓ K : Subgroup G) else 0 := by simp [fiber,U]
  have lawKH g : ways K H g=if g ∈ V then Nat.card (H ⊓ K : Subgroup G) else 0 := by
    simp [fiber,V,inf_comm]
  have total : ∑ g, ways H K g = Nat.card H * Nat.card K := by
    unfold ways
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : H × K ↦ (p.1:G)*p.2)),
      Nat.card_prod]
  have count : Nat.card H * Nat.card K = U.card * Nat.card (H ⊓ K : Subgroup G) := by
    rw [← total]; simp_rw [lawHK]; rw [sum_ite, sum_const_zero, add_zero, sum_const,
      smul_eq_mul, filter_mem_eq_of_subset (subset_univ _)]
  have norm g : (ways H K g:ℝ)/(Nat.card H*Nat.card K) = if g ∈ U then (1:ℝ)/U.card else 0 := by
    have c : (Nat.card H:ℝ)*Nat.card K = U.card*Nat.card (H ⊓ K : Subgroup G) := by
      exact_mod_cast count
    have hp : (0:ℝ) < Nat.card (H ⊓ K : Subgroup G) := by exact_mod_cast ip
    rw [c, lawHK]; split_ifs
    · field_simp
    · simp
  refine ⟨fun g ↦ by rw [lawHK]; split_ifs <;> simp [h],norm,?_,?_⟩
  · simp_rw [norm]
    have above : 0 ≤ 1/(U.card:ℝ)-1/q := sub_nonneg.mpr (one_div_le_one_div_of_le pos le)
    have term g : |(if g ∈ U then (1:ℝ)/U.card else 0)-1/q| =
        if g ∈ U then (1:ℝ)/U.card-1/q else 1/q := by
      by_cases m : g ∈ U
      · rw [ite_eq_left m,ite_eq_left m,abs_of_nonneg above]
      · simp only [ite_eq_right m,zero_sub,abs_neg]; exact abs_of_nonneg (by positivity)
    have yes : (univ.filter fun g ↦ g ∈ U) = U := filter_mem_eq_of_subset (subset_univ _)
    have no : (univ.filter fun g ↦ g ∉ U) = Uᶜ := by ext; simp
    simp_rw [term]; rw [sum_ite,yes,no]; simp only [sum_const,nsmul_eq_mul,card_compl,
      Nat.cast_sub (card_le_univ U)]; change ((U.card:ℝ)*(1/U.card-1/q)+(q-U.card)*(1/q))/2 = _
    field_simp; ring
  · constructor
    · intro eq; ext g; have z := eq g; rw [lawHK,lawKH] at z; split_ifs at z <;> grind
    · intro eq g; rw [lawHK,lawKH,eq]

end MathlibExt.Probability.UniformSubgroupProductLaw
