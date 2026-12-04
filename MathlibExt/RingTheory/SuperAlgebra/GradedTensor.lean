/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal

/-!
# Native parity gradings on Koszul tensor products

The factor gradings are arbitrary native `ZMod 2` families, not eigenspace
encodings. Factor grade involutions define tensor parity. Four factorwise
projections give its two total-degree projections and a genuine native tensor
grading, including in characteristic two. The carrier and multiplication remain
Mathlib's `GradedTensorProduct`; `of` is used only as a linear equivalence.

Signed commutation is a separate hypothesis `GradedAlgebra.IsSupercommutative`.
It supplies primitive supercommutative tensor data and the graded universal
property. Eigenspace identifications require two-cancellation; they are not used
to construct the native grading or the universal property.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct DirectSum

universe u v w z

namespace GradedTensorProduct

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

local notation "T" => 𝒜 ᵍ⊗[R] ℬ
local notation "p" => GradedAlgebra.gradeInvolution 𝒜
local notation "q" => GradedAlgebra.gradeInvolution ℬ

/-- Tensor parity for arbitrary native `ZMod 2` gradings is the native lift of
`includeLeft ∘ gradeInvolution 𝒜` and `includeRight ∘ gradeInvolution ℬ`.
It sends `a ⊗ b` to the tensor of the factor grade involutions, in every characteristic. -/
def parity : T →ₐ[R] T :=
  lift 𝒜 ℬ ((includeLeft 𝒜 ℬ).comp p) ((includeRight 𝒜 ℬ).comp q)
    (fun {i j} a b ↦ by
      let a' : 𝒜 i := ⟨p a, (GradedAlgebra.gradeInvolutionHom 𝒜).map_mem a.property⟩
      let b' : ℬ j := ⟨q b, (GradedAlgebra.gradeInvolutionHom ℬ).map_mem b.property⟩
      exact ((liftEquiv 𝒜 ℬ).symm (AlgHom.id R T)).property a' b')

/-- On a pure tensor, parity applies the native grade involution in each factor. -/
@[simp]
theorem parity_tmul (a : A) (b : B) :
    parity 𝒜 ℬ (a ᵍ⊗ₜ[R] b) = p a ᵍ⊗ₜ[R] q b :=
  tmul_one_mul_one_tmul 𝒜 ℬ (p a) (q b)

/-- Native tensor parity is involutive for arbitrary supplied factor gradings;
no inverse of two or eigenspace grading is needed. -/
theorem parity_involutive : Function.Involutive (parity 𝒜 ℬ) := by
  have h : (parity 𝒜 ℬ).comp (parity 𝒜 ℬ) = AlgHom.id R T := by
    apply algHom_ext
    · ext a
      change parity 𝒜 ℬ (parity 𝒜 ℬ (a ᵍ⊗ₜ[R] (1 : B))) = a ᵍ⊗ₜ[R] (1 : B)
      simp only [parity_tmul, map_one]
      rw [GradedAlgebra.gradeInvolution_involutive 𝒜 a]
    · ext b
      change parity 𝒜 ℬ (parity 𝒜 ℬ ((1 : A) ᵍ⊗ₜ[R] b)) = (1 : A) ᵍ⊗ₜ[R] b
      simp only [parity_tmul, map_one]
      rw [GradedAlgebra.gradeInvolution_involutive ℬ b]
  exact AlgHom.congr_fun h

/-- Apply the factor degree-`i` and degree-`j` projections, transporting through
Mathlib's linear equivalence `of`. This is a linear map, not an algebra homomorphism. -/
def parityComponent (i j : ZMod 2) : T →ₗ[R] T :=
  (of R 𝒜 ℬ).toLinearMap ∘ₗ
    TensorProduct.map (GradedAlgebra.proj 𝒜 i) (GradedAlgebra.proj ℬ j) ∘ₗ
      (of R 𝒜 ℬ).symm.toLinearMap

/-- A factorwise component of a pure tensor is the tensor of the factor projections. -/
@[simp]
theorem parityComponent_tmul (i j : ZMod 2) (a : A) (b : B) :
    parityComponent 𝒜 ℬ i j (a ᵍ⊗ₜ[R] b) =
      GradedAlgebra.proj 𝒜 i a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ j b := by
  simp [parityComponent, tmul]

private theorem proj_of_mem {k : ZMod 2} {x : A} (hx : x ∈ 𝒜 k) (i : ZMod 2) :
    GradedAlgebra.proj 𝒜 i x = if i = k then x else 0 := by
  by_cases h : i = k
  · subst i
    simpa [GradedAlgebra.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hx
  · have h' : k ≠ i := fun hk ↦ h hk.symm
    simpa [GradedAlgebra.proj_apply, h] using DirectSum.decompose_of_mem_ne 𝒜 hx h'

private theorem component_tmul_of_mem {i j : ZMod 2} {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) (k l : ZMod 2) :
    parityComponent 𝒜 ℬ k l (a ᵍ⊗ₜ[R] b) =
      if k = i ∧ l = j then a ᵍ⊗ₜ[R] b else 0 := by
  rw [parityComponent_tmul, proj_of_mem 𝒜 ha k, proj_of_mem ℬ hb l]
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [tmul, hk, hl]

/-- Factorwise native tensor projections are mutually orthogonal idempotents:
composing components `(i,j)` and `(k,l)` retains the second exactly when both
indices agree, and is zero otherwise. This holds in every scalar characteristic. -/
theorem parityComponent_comp (i j k l : ZMod 2) (x : T) :
    parityComponent 𝒜 ℬ i j (parityComponent 𝒜 ℬ k l x) =
      if i = k ∧ j = l then parityComponent 𝒜 ℬ k l x else 0 := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      simp only [parityComponent_tmul]
      have ha : GradedAlgebra.proj 𝒜 k a ∈ 𝒜 k := (DirectSum.decompose 𝒜 a k).property
      have hb : GradedAlgebra.proj ℬ l b ∈ ℬ l := (DirectSum.decompose ℬ b l).property
      rw [proj_of_mem 𝒜 ha i, proj_of_mem ℬ hb j]
      by_cases hi : i = k <;> by_cases hj : j = l <;> simp [tmul, hi, hj]
  | add x y hx hy =>
      have hxy := congrArg₂ (· + ·) hx hy
      by_cases h : i = k ∧ j = l <;> simpa [map_add, h] using hxy

/-- Tensor parity acts on a factorwise component by the sign of its total degree. -/
theorem parity_component (i j : ZMod 2) (x : T) :
    parity 𝒜 ℬ (parityComponent 𝒜 ℬ i j x) =
      (-1 : ℤˣ) ^ (i + j) • parityComponent 𝒜 ℬ i j x := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change parity 𝒜 ℬ (parityComponent 𝒜 ℬ i j (a ᵍ⊗ₜ[R] b)) =
        (-1 : ℤˣ) ^ (i + j) • parityComponent 𝒜 ℬ i j (a ᵍ⊗ₜ[R] b)
      rw [parityComponent_tmul, parity_tmul,
        GradedAlgebra.gradeInvolution_proj, GradedAlgebra.gradeInvolution_proj]
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
        simp [h11, tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Every native tensor is the sum of its four components, grouped by total parity. -/
theorem parityComponent_sum (x : T) :
    parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x +
      (parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x) = x := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change parityComponent 𝒜 ℬ 0 0 (a ᵍ⊗ₜ[R] b) +
        parityComponent 𝒜 ℬ 1 1 (a ᵍ⊗ₜ[R] b) +
          (parityComponent 𝒜 ℬ 0 1 (a ᵍ⊗ₜ[R] b) +
            parityComponent 𝒜 ℬ 1 0 (a ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b
      simp only [parityComponent_tmul]
      conv_rhs =>
        rw [← GradedAlgebra.proj_zero_add_proj_one 𝒜 a,
          ← GradedAlgebra.proj_zero_add_proj_one ℬ b]
      simp only [tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      abel
  | add x y hx hy =>
      simp only [map_add]
      have h := congrArg₂ (· + ·) hx hy
      abel_nf at h ⊢
      exact h

/-- Native tensor parity is the total-even component sum minus the total-odd sum. -/
theorem parity_eq_components (x : T) :
    parity 𝒜 ℬ x = parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x -
      (parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x) := by
  conv_lhs => rw [← parityComponent_sum 𝒜 ℬ x]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp [parity_component, h11, sub_eq_add_neg, add_comm]

/-- Under explicit two-cancellation in the tensor carrier, a parity-fixed element
is its total-even component sum. The arbitrary factor gradings do not imply this
cancellation hypothesis. -/
theorem eq_even_components (cancel_two : ∀ x : T, (2 : R) • x = 0 → x = 0)
    {x : T} (hx : parity 𝒜 ℬ x = x) :
    x = parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x := by
  let e := parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x
  let o := parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x
  have hd : e + o = x := parityComponent_sum 𝒜 ℬ x
  have hp : x = e - o := hx.symm.trans (parity_eq_components 𝒜 ℬ x)
  have ho : o = 0 := cancel_two o (by
    rw [two_smul R]
    exact eq_neg_iff_add_eq_zero.mp (add_left_cancel (hd.trans hp)))
  simpa only [ho, sub_zero] using hp

/-- Under explicit two-cancellation in the tensor carrier, an element negated by
parity is its total-odd component sum. This identification is not used to build
native tensor gradings in characteristic two. -/
theorem eq_odd_components (cancel_two : ∀ x : T, (2 : R) • x = 0 → x = 0)
    {x : T} (hx : parity 𝒜 ℬ x = -x) :
    x = parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x := by
  let e := parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x
  let o := parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x
  have hd : e + o = x := parityComponent_sum 𝒜 ℬ x
  have hp : -x = e - o := hx.symm.trans (parity_eq_components 𝒜 ℬ x)
  have hx' : x = -e + o := by simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hp
  have he : e = 0 := cancel_two e (by
    rw [two_smul R]
    exact eq_neg_iff_add_eq_zero.mp (add_right_cancel (hd.trans hx')))
  simpa only [he, zero_add] using hd.symm

/-- The native Koszul pure-product rule split by the right factor's projections:
the odd projection applies the left factor's grade involution to `c`.
Only the arbitrary factor gradings are assumed, not supercommutativity. -/
theorem tmul_mul_parity (a c : A) (b d : B) :
    (a ᵍ⊗ₜ[R] b * c ᵍ⊗ₜ[R] d : T) =
      (a * c) ᵍ⊗ₜ[R] (GradedAlgebra.proj ℬ 0 b * d) +
        (a * p c) ᵍ⊗ₜ[R] (GradedAlgebra.proj ℬ 1 b * d) := by
  let b0 := DirectSum.decompose ℬ b 0
  let b1 := DirectSum.decompose ℬ b 1
  let c0 := DirectSum.decompose 𝒜 c 0
  let c1 := DirectSum.decompose 𝒜 c 1
  have hb : (b0 : B) + (b1 : B) = b := GradedAlgebra.proj_zero_add_proj_one ℬ b
  have hc : (c0 : A) + (c1 : A) = c := GradedAlgebra.proj_zero_add_proj_one 𝒜 c
  have ht0 : (a ᵍ⊗ₜ[R] b : T) = a ᵍ⊗ₜ[R] (b0 : B) + a ᵍ⊗ₜ[R] (b1 : B) := by
    conv_lhs => rw [← hb]
    simp [tmul, TensorProduct.tmul_add]
  have ht1 : (c ᵍ⊗ₜ[R] d : T) = (c0 : A) ᵍ⊗ₜ[R] d + (c1 : A) ᵍ⊗ₜ[R] d := by
    conv_lhs => rw [← hc]
    simp [tmul, TensorProduct.add_tmul]
  rw [ht0, ht1, mul_add, add_mul, add_mul,
    tmul_zero_coe_mul_coe_tmul 𝒜 ℬ a b0 c0 d,
    tmul_coe_mul_zero_coe_tmul 𝒜 ℬ a b1 c0 d,
    tmul_zero_coe_mul_coe_tmul 𝒜 ℬ a b0 c1 d,
    tmul_coe_mul_coe_tmul 𝒜 ℬ a b1 c1 d]
  simp only [one_mul, uzpow_one, Units.neg_smul, one_smul]
  calc
    _ = (a * ((c0 : A) + (c1 : A))) ᵍ⊗ₜ[R] ((b0 : B) * d) +
        (a * ((c0 : A) - (c1 : A))) ᵍ⊗ₜ[R] ((b1 : B) * d) := by
      simp only [mul_add, mul_sub, tmul, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, map_add, map_sub]
      abel
    _ = _ := by
      rw [hc]
      have hp : p c = (c0 : A) - (c1 : A) := GradedAlgebra.gradeInvolution_apply 𝒜 c
      rw [← hp]
      rfl

/-- The total-degree projection: degree zero is the sum of components `(0,0)`
and `(1,1)`; degree one is the sum of `(0,1)` and `(1,0)`. It is native-linear,
and does not use eigenspaces or an inverse of two. -/
def parityProjection (i : ZMod 2) : T →ₗ[R] T :=
  if i = 0 then parityComponent 𝒜 ℬ 0 0 + parityComponent 𝒜 ℬ 1 1
    else parityComponent 𝒜 ℬ 0 1 + parityComponent 𝒜 ℬ 1 0

/-- The total-degree native grading family is the range of each total projection.
The scalar characteristic is unrestricted; these ranges are not defined as parity eigenspaces. -/
def grading (i : ZMod 2) : Submodule R T := LinearMap.range (parityProjection 𝒜 ℬ i)

/-- The two total-degree projections sum to the identity on the native tensor carrier. -/
theorem parityProjection_add (x : T) :
    parityProjection 𝒜 ℬ 0 x + parityProjection 𝒜 ℬ 1 x = x := by
  simpa [parityProjection] using parityComponent_sum 𝒜 ℬ x

/-- Total-degree projections are orthogonal idempotents in every characteristic. -/
theorem parityProjection_comp (i j : ZMod 2) (x : T) :
    parityProjection 𝒜 ℬ i (parityProjection 𝒜 ℬ j x) =
      if i = j then parityProjection 𝒜 ℬ j x else 0 := by
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    simp [parityProjection, map_add, parityComponent_comp]

/-- A pure tensor of factor degrees `i,j` belongs to total native degree `i+j`.
No supercommutativity or two-cancellation is assumed. -/
theorem tmul_mem_grading {i j : ZMod 2} {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) : (a ᵍ⊗ₜ[R] b : T) ∈ grading 𝒜 ℬ (i + j) := by
  refine ⟨a ᵍ⊗ₜ[R] b, ?_⟩
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    simp [parityProjection, component_tmul_of_mem 𝒜 ℬ ha hb, h11]

/-- Products of factorwise components have the sum of their total degrees in the
native tensor grading. This uses the actual Koszul multiplication, with no
supercommutativity hypothesis on the factors. -/
theorem parityComponent_mul_mem_grading (i j k l : ZMod 2) (x y : T) :
    parityComponent 𝒜 ℬ i j x * parityComponent 𝒜 ℬ k l y ∈
      grading 𝒜 ℬ ((i + j) + (k + l)) := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  obtain ⟨y, rfl⟩ := (of R 𝒜 ℬ).surjective y
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
          simp only [parityComponent_tmul]
          change (GradedAlgebra.proj 𝒜 i a ᵍ⊗ₜ[R] (DirectSum.decompose ℬ b j : B)) *
            ((DirectSum.decompose 𝒜 c k : A) ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ l d) ∈ _
          rw [tmul_coe_mul_coe_tmul 𝒜 ℬ]
          have hm := tmul_mem_grading 𝒜 ℬ
            (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a i).property
              (DirectSum.decompose 𝒜 c k).property)
            (SetLike.mul_mem_graded (DirectSum.decompose ℬ b j).property
              (DirectSum.decompose ℬ d l).property)
          have ht : (i + k) + (j + l) = (i + j) + (k + l) := by abel
          rw [ht] at hm
          rcases ZMod.eq_zero_or_one (j * k) with hs | hs
          · simpa only [hs, uzpow_zero, one_smul, GradedAlgebra.proj_apply] using hm
          · simpa only [hs, uzpow_one, Units.neg_smul, one_smul,
              GradedAlgebra.proj_apply] using
              (grading 𝒜 ℬ ((i + j) + (k + l))).neg_mem hm
      | add y z hy hz =>
          simp only [map_add, mul_add]
          exact (grading 𝒜 ℬ _).add_mem hy hz
  | add x z hx hz =>
      simp only [map_add, add_mul]
      exact (grading 𝒜 ℬ _).add_mem hx hz

/-- Products of total projections have degree `i+j` in the native tensor grading. -/
theorem parityProjection_mul_mem_grading (i j : ZMod 2) (x y : T) :
    parityProjection 𝒜 ℬ i x * parityProjection 𝒜 ℬ j y ∈ grading 𝒜 ℬ (i + j) := by
  have h (a b c d : ZMod 2) (ha : a + b = i) (hb : c + d = j) :
      parityComponent 𝒜 ℬ a b x * parityComponent 𝒜 ℬ c d y ∈ grading 𝒜 ℬ (i + j) := by
    simpa only [ha, hb] using parityComponent_mul_mem_grading 𝒜 ℬ a b c d x y
  have h0 (z : T) : parityProjection 𝒜 ℬ 0 z =
      parityComponent 𝒜 ℬ 0 0 z + parityComponent 𝒜 ℬ 1 1 z := by
    simp [parityProjection]
  have h1 (z : T) : parityProjection 𝒜 ℬ 1 z =
      parityComponent 𝒜 ℬ 0 1 z + parityComponent 𝒜 ℬ 1 0 z := by
    simp [parityProjection]
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl
  all_goals simp only [h0, h1]
  all_goals rw [add_mul, mul_add, mul_add]
  · exact (grading 𝒜 ℬ _).add_mem
      ((grading 𝒜 ℬ _).add_mem (h 0 0 0 0 (by decide) (by decide))
        (h 0 0 1 1 (by decide) (by decide)))
      ((grading 𝒜 ℬ _).add_mem (h 1 1 0 0 (by decide) (by decide))
        (h 1 1 1 1 (by decide) (by decide)))
  · exact (grading 𝒜 ℬ _).add_mem
      ((grading 𝒜 ℬ _).add_mem (h 0 0 0 1 (by decide) (by decide))
        (h 0 0 1 0 (by decide) (by decide)))
      ((grading 𝒜 ℬ _).add_mem (h 1 1 0 1 (by decide) (by decide))
        (h 1 1 1 0 (by decide) (by decide)))
  · exact (grading 𝒜 ℬ _).add_mem
      ((grading 𝒜 ℬ _).add_mem (h 0 1 0 0 (by decide) (by decide))
        (h 0 1 1 1 (by decide) (by decide)))
      ((grading 𝒜 ℬ _).add_mem (h 1 0 0 0 (by decide) (by decide))
        (h 1 0 1 1 (by decide) (by decide)))
  · exact (grading 𝒜 ℬ _).add_mem
      ((grading 𝒜 ℬ _).add_mem (h 0 1 0 1 (by decide) (by decide))
        (h 0 1 1 0 (by decide) (by decide)))
      ((grading 𝒜 ℬ _).add_mem (h 1 0 0 1 (by decide) (by decide))
        (h 1 0 1 0 (by decide) (by decide)))

/-- The total-degree ranges form a native `GradedAlgebra` on Mathlib's Koszul
carrier. Its decomposition is the two total projections; both inverse laws
and degree-additive multiplication hold without any characteristic restriction. -/
instance gradingGradedAlgebra : GradedAlgebra (grading 𝒜 ℬ) := by
  letI : SetLike.GradedMonoid (grading 𝒜 ℬ) :=
    { one_mem := by
        have h := tmul_mem_grading 𝒜 ℬ
          (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded ℬ)
        rw [show (1 : A) ᵍ⊗ₜ[R] (1 : B) = (1 : T) from rfl] at h
        simpa only [zero_add] using h
      mul_mem := fun i j x y hx hy ↦ by
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨y, rfl⟩ := hy
        exact parityProjection_mul_mem_grading 𝒜 ℬ i j x y }
  let e : T →ₗ[R] grading 𝒜 ℬ 0 :=
    (parityProjection 𝒜 ℬ 0).codRestrict _ (LinearMap.mem_range_self _)
  let o : T →ₗ[R] grading 𝒜 ℬ 1 :=
    (parityProjection 𝒜 ℬ 1).codRestrict _ (LinearMap.mem_range_self _)
  let d := (DirectSum.lof R (ZMod 2) (fun i ↦ grading 𝒜 ℬ i) 0).comp e +
    (DirectSum.lof R (ZMod 2) (fun i ↦ grading 𝒜 ℬ i) 1).comp o
  letI : DirectSum.Decomposition (grading 𝒜 ℬ) :=
    DirectSum.Decomposition.ofLinearMap _ d (by
      apply LinearMap.ext
      intro x
      simp only [d, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change parityProjection 𝒜 ℬ 0 x + parityProjection 𝒜 ℬ 1 x = x
      exact parityProjection_add 𝒜 ℬ x) (by
      apply DirectSum.linearMap_ext
      intro i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · apply LinearMap.ext
        intro x
        obtain ⟨y, hy⟩ := x.property
        have he : e (x : T) = x := by
          apply Subtype.ext
          change parityProjection 𝒜 ℬ 0 (x : T) = x
          rw [← hy]
          simpa using parityProjection_comp 𝒜 ℬ 0 0 y
        have ho : o (x : T) = 0 := by
          apply Subtype.ext
          change parityProjection 𝒜 ℬ 1 (x : T) = 0
          rw [← hy]
          simpa using parityProjection_comp 𝒜 ℬ 1 0 y
        simp [d, he, ho]
      · apply LinearMap.ext
        intro x
        obtain ⟨y, hy⟩ := x.property
        have he : e (x : T) = 0 := by
          apply Subtype.ext
          change parityProjection 𝒜 ℬ 0 (x : T) = 0
          rw [← hy]
          simpa using parityProjection_comp 𝒜 ℬ 0 1 y
        have ho : o (x : T) = x := by
          apply Subtype.ext
          change parityProjection 𝒜 ℬ 1 (x : T) = x
          rw [← hy]
          simpa using parityProjection_comp 𝒜 ℬ 1 1 y
        simp [d, he, ho])
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

/-- Native projections of the constructed total grading are exactly the total
component projections. This identifies actual degrees, not parity eigenspaces. -/
theorem proj_grading (i : ZMod 2) (x : T) :
    GradedAlgebra.proj (grading 𝒜 ℬ) i x = parityProjection 𝒜 ℬ i x := by
  have he : parityProjection 𝒜 ℬ 0 x ∈ grading 𝒜 ℬ 0 := ⟨x, rfl⟩
  have ho : parityProjection 𝒜 ℬ 1 x ∈ grading 𝒜 ℬ 1 := ⟨x, rfl⟩
  conv_lhs => rw [← parityProjection_add 𝒜 ℬ x, map_add]
  rw [proj_of_mem (grading 𝒜 ℬ) he i, proj_of_mem (grading 𝒜 ℬ) ho i]
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;> simp

/-- Factorwise tensor parity is the grade involution of the constructed native
total grading. This holds even when its two eigenspaces coincide in characteristic two. -/
theorem parity_eq_gradeInvolution :
    parity 𝒜 ℬ = GradedAlgebra.gradeInvolution (grading 𝒜 ℬ) := by
  apply AlgHom.ext
  intro x
  rw [GradedAlgebra.gradeInvolution_apply, proj_grading, proj_grading]
  simpa [parityProjection] using parity_eq_components 𝒜 ℬ x

/-- Under the separate factorwise Koszul sign laws, homogeneous pure tensors
commute with the sign of their total degrees. Arbitrary native factor gradings
are used, with no cancellation or inverse of two. -/
theorem tmul_supercomm (h𝒜 : GradedAlgebra.IsSupercommutative 𝒜)
    (hℬ : GradedAlgebra.IsSupercommutative ℬ)
    {i j k l : ZMod 2} (a : 𝒜 i) (b : ℬ j) (c : 𝒜 k) (d : ℬ l) :
    ((a : A) ᵍ⊗ₜ[R] (b : B) * (c : A) ᵍ⊗ₜ[R] (d : B) : T) =
      (-1 : ℤˣ) ^ ((i + j) * (k + l)) •
        ((c : A) ᵍ⊗ₜ[R] (d : B) * (a : A) ᵍ⊗ₜ[R] (b : B)) := by
  rw [tmul_coe_mul_coe_tmul, tmul_coe_mul_coe_tmul,
    h𝒜 a.property c.property, hℬ b.property d.property]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one k with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one l with rfl | rfl <;>
    simp [h11, tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- Factorwise components obey the total-degree sign law under the signed
commutation hypotheses on the arbitrary factor gradings, in every characteristic. -/
theorem parityComponent_supercomm (h𝒜 : GradedAlgebra.IsSupercommutative 𝒜)
    (hℬ : GradedAlgebra.IsSupercommutative ℬ) (i j k l : ZMod 2) (x y : T) :
    parityComponent 𝒜 ℬ i j x * parityComponent 𝒜 ℬ k l y =
      (-1 : ℤˣ) ^ ((i + j) * (k + l)) •
        (parityComponent 𝒜 ℬ k l y * parityComponent 𝒜 ℬ i j x) := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  obtain ⟨y, rfl⟩ := (of R 𝒜 ℬ).surjective y
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
          simpa only [parityComponent_tmul, GradedAlgebra.proj_apply] using
            tmul_supercomm 𝒜 ℬ h𝒜 hℬ (DirectSum.decompose 𝒜 a i)
              (DirectSum.decompose ℬ b j) (DirectSum.decompose 𝒜 c k)
              (DirectSum.decompose ℬ d l)
      | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz, smul_add]
  | add x z hx hz => simp only [map_add, add_mul, mul_add, hx, hz, smul_add]

/-- Under the factor sign laws, every total-even component is central in the
native Koszul tensor product. No eigenspace identification is used. -/
theorem parityComponent_central (h𝒜 : GradedAlgebra.IsSupercommutative 𝒜)
    (hℬ : GradedAlgebra.IsSupercommutative ℬ) (i j : ZMod 2) (hij : i + j = 0) (x y : T) :
    parityComponent 𝒜 ℬ i j x * y = y * parityComponent 𝒜 ℬ i j x := by
  have h00 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ i j 0 0 x y
  have h11 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ i j 1 1 x y
  have h01 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ i j 0 1 x y
  have h10 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ i j 1 0 x y
  simp only [hij, zero_mul, uzpow_zero, one_smul] at h00 h11 h01 h10
  conv_lhs => rw [← parityComponent_sum 𝒜 ℬ y]
  conv_rhs => rw [← parityComponent_sum 𝒜 ℬ y]
  simp only [mul_add, add_mul, h00, h11, h01, h10]

/-- Supercommutative parity data on the native Koszul tensor of arbitrary graded
algebras satisfying the factor sign laws. Its parity is the factorwise grade
involution; fixed elements are central and negated elements anticommute.
No cancellation, inverse of two or eigenspace grading is required. -/
def superCommAlgebra (h𝒜 : GradedAlgebra.IsSupercommutative 𝒜)
    (hℬ : GradedAlgebra.IsSupercommutative ℬ) : SuperCommAlgebra R T := by
  let e := fun x : T ↦ parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x
  let o := fun x : T ↦ parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x
  have hd (x) : e x + o x = x := parityComponent_sum 𝒜 ℬ x
  have hp (x) : parity 𝒜 ℬ x = e x - o x := parity_eq_components 𝒜 ℬ x
  have he (x y) : e x * y = y * e x := by
    change (parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x) * y =
      y * (parityComponent 𝒜 ℬ 0 0 x + parityComponent 𝒜 ℬ 1 1 x)
    rw [add_mul, mul_add, parityComponent_central 𝒜 ℬ h𝒜 hℬ 0 0 (by decide),
      parityComponent_central 𝒜 ℬ h𝒜 hℬ 1 1 (by decide)]
  have ho (x y) : o x * o y = -(o y * o x) := by
    change (parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x) *
      (parityComponent 𝒜 ℬ 0 1 y + parityComponent 𝒜 ℬ 1 0 y) =
      -((parityComponent 𝒜 ℬ 0 1 y + parityComponent 𝒜 ℬ 1 0 y) *
        (parityComponent 𝒜 ℬ 0 1 x + parityComponent 𝒜 ℬ 1 0 x))
    have h01 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ 0 1 0 1 x y
    have h10 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ 0 1 1 0 x y
    have h11 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ 1 0 0 1 x y
    have h00 := parityComponent_supercomm 𝒜 ℬ h𝒜 hℬ 1 0 1 0 x y
    simp only [zero_add, add_zero, one_mul, uzpow_one, Units.neg_smul,
      one_smul] at h01 h10 h11 h00
    simp only [add_mul, mul_add]
    rw [h01, h10, h11, h00]
    abel
  have ht (x y) : x * y = e y * x + o y * parity 𝒜 ℬ x := by
    calc
      x * y = (e x + o x) * (e y + o y) := congrArg₂ (· * ·) (hd x).symm (hd y).symm
      _ = e y * (e x + o x) + o y * (e x - o x) := by
        rw [add_mul, mul_add (e x) (e y) (o y), mul_add (o x) (e y) (o y),
          he x (e y), he x (o y), ← he y (o x), ho x y]
        simp only [mul_add, mul_sub]
        abel
      _ = e y * x + o y * parity 𝒜 ℬ x := by rw [hd, ← hp]
  refine
    { parity := parity 𝒜 ℬ
      involutive := parity_involutive 𝒜 ℬ
      even_central := ?_
      odd_anticomm := ?_ }
  · intro x hx y
    rw [ht, hx, ← add_mul, hd]
  · intro x y hx hy
    rw [ht, hx, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← hp, hy, neg_mul]

section UniversalProperty

variable {C : Type z} [Ring C] [Algebra R C]
variable (𝒞 : ZMod 2 → Submodule R C) [GradedAlgebra 𝒞]

/-- An algebra map with pure-tensor formula `h(a ⊗ b)=f(a)*g(b)`, for graded maps
`f,g` into an arbitrary graded target, sends component `(i,j)` into degree `i+j`.
Only that formula and the three native gradings are used, not target supercommutativity. -/
theorem map_parityComponent_mem (h : T →ₐ[R] C) (f : 𝒜 →ₐᵍ[R] 𝒞) (g : ℬ →ₐᵍ[R] 𝒞)
    (htmul : ∀ a b, h (a ᵍ⊗ₜ[R] b) = f a * g b) (i j : ZMod 2) (x : T) :
    h (parityComponent 𝒜 ℬ i j x) ∈ 𝒞 (i + j) := by
  obtain ⟨x, rfl⟩ := (of R 𝒜 ℬ).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [parityComponent_tmul, htmul]
      have hf : f (GradedAlgebra.proj 𝒜 i a) ∈ 𝒞 i :=
        f.map_mem (DirectSum.decompose 𝒜 a i).property
      have hg : g (GradedAlgebra.proj ℬ j b) ∈ 𝒞 j :=
        g.map_mem (DirectSum.decompose ℬ b j).property
      exact SetLike.mul_mem_graded hf hg
  | add x y hx hy =>
      simp only [map_add]
      exact (𝒞 _).add_mem hx hy

/-- The native graded lift of two graded maps into a target satisfying the
Koszul sign law. Its source uses the constructed total grading of the actual
Koszul tensor, not a parity-eigenspace grading. It sends `a ⊗ b` to `f a * g b`
and is valid in every scalar characteristic. -/
def parityLift (h𝒞 : GradedAlgebra.IsSupercommutative 𝒞)
    (f : 𝒜 →ₐᵍ[R] 𝒞) (g : ℬ →ₐᵍ[R] 𝒞) : grading 𝒜 ℬ →ₐᵍ[R] 𝒞 := by
  let h : T →ₐ[R] C := lift 𝒜 ℬ f.toAlgHom g.toAlgHom (fun {i j} a b ↦ by
    have hf : f.toAlgHom (a : A) ∈ 𝒞 i := f.map_mem a.property
    have hg : g.toAlgHom (b : B) ∈ 𝒞 j := g.map_mem b.property
    simpa only [mul_comm i j] using h𝒞 hf hg)
  refine { __ := h, map_mem := ?_ }
  intro i x hx
  change h x ∈ 𝒞 i
  obtain ⟨y, hy⟩ := hx
  rw [← hy]
  have hm (a b : ZMod 2) : h (parityComponent 𝒜 ℬ a b y) ∈ 𝒞 (a + b) :=
    map_parityComponent_mem 𝒜 ℬ 𝒞 h f g (fun _ _ ↦ rfl) a b y
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · change h (parityComponent 𝒜 ℬ 0 0 y + parityComponent 𝒜 ℬ 1 1 y) ∈ 𝒞 0
    rw [map_add]
    exact (𝒞 0).add_mem (hm 0 0) (hm 1 1)
  · change h (parityComponent 𝒜 ℬ 0 1 y + parityComponent 𝒜 ℬ 1 0 y) ∈ 𝒞 1
    rw [map_add]
    exact (𝒞 1).add_mem (hm 0 1) (hm 1 0)

/-- The native graded lift has the product formula on pure tensors, for arbitrary
native source and target gradings and the target Koszul sign law. -/
@[simp]
theorem parityLift_tmul (h𝒞 : GradedAlgebra.IsSupercommutative 𝒞)
    (f : 𝒜 →ₐᵍ[R] 𝒞) (g : ℬ →ₐᵍ[R] 𝒞) (a : A) (b : B) :
    parityLift 𝒜 ℬ 𝒞 h𝒞 f g (a ᵍ⊗ₜ[R] b) = f a * g b := rfl

/-- The native left inclusion `a ↦ a ⊗ 1` as a graded map to the constructed
total tensor grading, without any characteristic restriction. -/
def parityIncludeLeft : 𝒜 →ₐᵍ[R] grading 𝒜 ℬ where
  __ := includeLeft 𝒜 ℬ
  map_mem := by
    intro i a ha
    change (a ᵍ⊗ₜ[R] (1 : B) : T) ∈ grading 𝒜 ℬ i
    simpa only [add_zero] using tmul_mem_grading 𝒜 ℬ ha (SetLike.one_mem_graded ℬ)

/-- The native right inclusion `b ↦ 1 ⊗ b` as a graded map to the constructed
total tensor grading, without any characteristic restriction. -/
def parityIncludeRight : ℬ →ₐᵍ[R] grading 𝒜 ℬ where
  __ := includeRight 𝒜 ℬ
  map_mem := by
    intro i b hb
    change ((1 : A) ᵍ⊗ₜ[R] b : T) ∈ grading 𝒜 ℬ i
    simpa only [zero_add] using tmul_mem_grading 𝒜 ℬ (SetLike.one_mem_graded 𝒜) hb

/-- Graded maps from two arbitrary native `ZMod 2`-graded algebras into a target
satisfying the sign law correspond to graded maps from their native Koszul tensor
with its constructed total grading. The forward map multiplies images; the
inverse restricts along the actual factor inclusions. Both inverse laws hold,
with independent scalar, factor and target universes and no restriction on characteristic. -/
def parityHomEquiv (h𝒞 : GradedAlgebra.IsSupercommutative 𝒞) :
    ((𝒜 →ₐᵍ[R] 𝒞) × (ℬ →ₐᵍ[R] 𝒞)) ≃ (grading 𝒜 ℬ →ₐᵍ[R] 𝒞) where
  toFun fg := parityLift 𝒜 ℬ 𝒞 h𝒞 fg.1 fg.2
  invFun h := (h.comp (parityIncludeLeft 𝒜 ℬ), h.comp (parityIncludeRight 𝒜 ℬ))
  left_inv fg := by
    apply Prod.ext
    · ext x
      change fg.1 x * fg.2 1 = fg.1 x
      rw [map_one, mul_one]
    · ext x
      change fg.1 1 * fg.2 x = fg.2 x
      rw [map_one, one_mul]
  right_inv h := by
    apply GradedAlgHom.coe_toAlgHom_injective
    apply algHom_ext
    · ext a
      change h (a ᵍ⊗ₜ[R] (1 : B)) * h ((1 : A) ᵍ⊗ₜ[R] (1 : B)) =
        h (a ᵍ⊗ₜ[R] (1 : B))
      simp only [show (1 : A) ᵍ⊗ₜ[R] (1 : B) = (1 : T) from rfl, map_one, mul_one]
    · ext b
      change h ((1 : A) ᵍ⊗ₜ[R] (1 : B)) * h ((1 : A) ᵍ⊗ₜ[R] b) =
        h ((1 : A) ᵍ⊗ₜ[R] b)
      simp only [show (1 : A) ᵍ⊗ₜ[R] (1 : B) = (1 : T) from rfl, map_one, one_mul]

end UniversalProperty

/-- Eigenspace specialization of the native tensor-parity formula: for supplied
`±1` eigenspace gradings, factor grade involutions are the given endomorphisms.
The supplied gradings force both carriers to be two-torsion-free; no scalar
inverse of two is additionally required. -/
theorem parity_tmul_of_eigenspace (p₀ : A →ₐ[R] A) (q₀ : B →ₐ[R] B)
    [GradedAlgebra p₀.parityPiece] [GradedAlgebra q₀.parityPiece] (a : A) (b : B) :
    parity p₀.parityPiece q₀.parityPiece (a ᵍ⊗ₜ[R] b) = p₀ a ᵍ⊗ₜ[R] q₀ b := by
  rw [parity_tmul, p₀.gradeInvolution_parityPiece, q₀.gradeInvolution_parityPiece]

end GradedTensorProduct
