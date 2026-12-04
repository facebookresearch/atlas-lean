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
# Factorwise parity on the Koszul tensor product

The multiplication and underlying linear tensor equivalence are Mathlib's
`GradedTensorProduct`. The parity map sends `a ⊗ b` to `p a ⊗ q b`. Native
homogeneous projections in the factors give four components with total degrees
`i+j`. Their sign laws prove supercommutativity; identifying fixed/negated
elements with total-even/total-odd sums requires cancellation of two.

The universal property uses native `GradedAlgHom`, with independent scalar,
factor and target universes. Its factor restrictions are the actual native
left and right inclusions, not maps through a commutative tensor algebra.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w z

namespace GradedTensorProduct

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

local notation "T" => p.parityPiece ᵍ⊗[R] q.parityPiece

/-- For supplied eigenspace gradings of `p` and `q`, parity on the native Koszul
tensor product is the lift of `includeLeft ∘ p` and `includeRight ∘ q`.
Its pure-tensor formula is `a ⊗ b ↦ p a ⊗ q b`. -/
def parity : T →ₐ[R] T :=
  lift p.parityPiece q.parityPiece
    ((includeLeft p.parityPiece q.parityPiece).comp p)
    ((includeRight p.parityPiece q.parityPiece).comp q) (fun {i j} a b ↦ by
      let a' : p.parityPiece i :=
        ⟨p a, p.map_mem_parityPiece p p (fun _ ↦ rfl) a.property⟩
      let b' : q.parityPiece j :=
        ⟨q b, q.map_mem_parityPiece q q (fun _ ↦ rfl) b.property⟩
      exact ((liftEquiv p.parityPiece q.parityPiece).symm (AlgHom.id R T)).property a' b')

/-- Tensor parity acts on pure tensors by applying parity in both factors. -/
@[simp]
theorem parity_tmul (a : A) (b : B) :
    parity p q (a ᵍ⊗ₜ[R] b) = (p a) ᵍ⊗ₜ[R] (q b) := by
  exact tmul_one_mul_one_tmul p.parityPiece q.parityPiece (p a) (q b)

/-- If the factor parity endomorphisms are involutive, tensor parity is involutive. -/
theorem parity_involutive (hp : Function.Involutive p) (hq : Function.Involutive q) :
    Function.Involutive (parity p q) := by
  have h : (parity p q).comp (parity p q) = AlgHom.id R T := by
    apply algHom_ext
    · ext a
      change parity p q (parity p q (a ᵍ⊗ₜ[R] (1 : B))) = a ᵍ⊗ₜ[R] (1 : B)
      simp only [parity_tmul, map_one]
      rw [hp a]
    · ext b
      change parity p q (parity p q ((1 : A) ᵍ⊗ₜ[R] b)) = (1 : A) ᵍ⊗ₜ[R] b
      simp only [parity_tmul, map_one]
      rw [hq b]
  exact AlgHom.congr_fun h

/-- Apply the native degree-`i` and degree-`j` projections in the two factors,
transporting through Mathlib's linear equivalence `GradedTensorProduct.of`.
This is a linear map, not an algebra homomorphism. -/
def parityComponent (i j : ZMod 2) : T →ₗ[R] T :=
  (of R p.parityPiece q.parityPiece).toLinearMap ∘ₗ
    TensorProduct.map (GradedAlgebra.proj p.parityPiece i)
      (GradedAlgebra.proj q.parityPiece j) ∘ₗ
        (of R p.parityPiece q.parityPiece).symm.toLinearMap

/-- A factorwise parity component of a pure tensor is the tensor of the two projections. -/
@[simp]
theorem parityComponent_tmul (i j : ZMod 2) (a : A) (b : B) :
    parityComponent p q i j (a ᵍ⊗ₜ[R] b) =
      (GradedAlgebra.proj p.parityPiece i a) ᵍ⊗ₜ[R]
        (GradedAlgebra.proj q.parityPiece j b) := by
  simp [parityComponent, tmul]

/-- Tensor parity acts on a factorwise component by the sign of its total degree `i+j`. -/
theorem parity_component (i j : ZMod 2) (x : T) :
    parity p q (parityComponent p q i j x) =
      (-1 : ℤˣ) ^ (i + j) • parityComponent p q i j x := by
  obtain ⟨x, rfl⟩ := (of R p.parityPiece q.parityPiece).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change parity p q (parityComponent p q i j (a ᵍ⊗ₜ[R] b)) =
        (-1 : ℤˣ) ^ (i + j) • parityComponent p q i j (a ᵍ⊗ₜ[R] b)
      rw [parityComponent_tmul, parity_tmul,
        p.parity_apply_proj, q.parity_apply_proj]
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
        simp [h11, tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Every tensor is the sum of its four factorwise parity components, grouped by total parity. -/
theorem parityComponent_sum (x : T) :
    parityComponent p q 0 0 x + parityComponent p q 1 1 x +
      (parityComponent p q 0 1 x + parityComponent p q 1 0 x) = x := by
  obtain ⟨x, rfl⟩ := (of R p.parityPiece q.parityPiece).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change parityComponent p q 0 0 (a ᵍ⊗ₜ[R] b) +
        parityComponent p q 1 1 (a ᵍ⊗ₜ[R] b) +
          (parityComponent p q 0 1 (a ᵍ⊗ₜ[R] b) +
            parityComponent p q 1 0 (a ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b
      simp only [parityComponent_tmul]
      conv_rhs =>
        rw [← GradedAlgebra.proj_zero_add_proj_one p.parityPiece a,
          ← GradedAlgebra.proj_zero_add_proj_one q.parityPiece b]
      simp only [tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      abel
  | add x y hx hy =>
      simp only [map_add]
      have h := congrArg₂ (· + ·) hx hy
      abel_nf at h ⊢
      exact h

/-- Tensor parity is its total-even component sum minus its total-odd component sum. -/
theorem parity_eq_components (x : T) :
    parity p q x = parityComponent p q 0 0 x + parityComponent p q 1 1 x -
      (parityComponent p q 0 1 x + parityComponent p q 1 0 x) := by
  conv_lhs => rw [← parityComponent_sum p q x]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp [parity_component, h11, sub_eq_add_neg, add_comm]

/-- If two can be cancelled in the tensor carrier, an element fixed by tensor
parity is its total-even component sum. No inverse of two is assumed. -/
theorem eq_even_components
    (cancel_two : ∀ x : T, (2 : R) • x = 0 → x = 0) {x : T}
    (hx : parity p q x = x) :
    x = parityComponent p q 0 0 x + parityComponent p q 1 1 x := by
  let e := parityComponent p q 0 0 x + parityComponent p q 1 1 x
  let o := parityComponent p q 0 1 x + parityComponent p q 1 0 x
  have hd : e + o = x := parityComponent_sum p q x
  have hp : x = e - o := hx.symm.trans (parity_eq_components p q x)
  have ho : o = 0 := cancel_two o (by
    rw [two_smul R]
    exact eq_neg_iff_add_eq_zero.mp (add_left_cancel (hd.trans hp)))
  simpa only [ho, sub_zero] using hp

/-- If two can be cancelled in the tensor carrier, an element negated by tensor
parity is its total-odd component sum. -/
theorem eq_odd_components
    (cancel_two : ∀ x : T, (2 : R) • x = 0 → x = 0) {x : T}
    (hx : parity p q x = -x) :
    x = parityComponent p q 0 1 x + parityComponent p q 1 0 x := by
  let e := parityComponent p q 0 0 x + parityComponent p q 1 1 x
  let o := parityComponent p q 0 1 x + parityComponent p q 1 0 x
  have hd : e + o = x := parityComponent_sum p q x
  have hp : -x = e - o := hx.symm.trans (parity_eq_components p q x)
  have hx' : x = -e + o := by simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hp
  have he : e = 0 := cancel_two e (by
    rw [two_smul R]
    exact eq_neg_iff_add_eq_zero.mp (add_right_cancel (hd.trans hx')))
  simpa only [he, zero_add] using hd.symm

/-- In a native Koszul tensor product with supplied parity eigenspace gradings,
multiplication by a pure tensor splits the right factor of the first tensor
into its even and odd projections. The odd projection applies parity to the
second left factor. No supercommutativity or inverse of two is needed. -/
theorem tmul_mul_parity (a c : A) (b d : B) :
    (a ᵍ⊗ₜ[R] b * c ᵍ⊗ₜ[R] d : T) =
      (a * c) ᵍ⊗ₜ[R] (GradedAlgebra.proj q.parityPiece 0 b * d) +
        (a * p c) ᵍ⊗ₜ[R] (GradedAlgebra.proj q.parityPiece 1 b * d) := by
  let b0 := DirectSum.decompose q.parityPiece b 0
  let b1 := DirectSum.decompose q.parityPiece b 1
  let c0 := DirectSum.decompose p.parityPiece c 0
  let c1 := DirectSum.decompose p.parityPiece c 1
  have hb : (b0 : B) + (b1 : B) = b :=
    GradedAlgebra.proj_zero_add_proj_one q.parityPiece b
  have hc : (c0 : A) + (c1 : A) = c :=
    GradedAlgebra.proj_zero_add_proj_one p.parityPiece c
  have ht0 : (a ᵍ⊗ₜ[R] b : T) = a ᵍ⊗ₜ[R] (b0 : B) + a ᵍ⊗ₜ[R] (b1 : B) := by
    conv_lhs => rw [← hb]
    simp [tmul, TensorProduct.tmul_add]
  have ht1 : (c ᵍ⊗ₜ[R] d : T) = (c0 : A) ᵍ⊗ₜ[R] d + (c1 : A) ᵍ⊗ₜ[R] d := by
    conv_lhs => rw [← hc]
    simp [tmul, TensorProduct.add_tmul]
  rw [ht0, ht1, mul_add, add_mul, add_mul,
    tmul_zero_coe_mul_coe_tmul p.parityPiece q.parityPiece a b0 c0 d,
    tmul_coe_mul_zero_coe_tmul p.parityPiece q.parityPiece a b1 c0 d,
    tmul_zero_coe_mul_coe_tmul p.parityPiece q.parityPiece a b0 c1 d,
    tmul_coe_mul_coe_tmul p.parityPiece q.parityPiece a b1 c1 d]
  simp only [one_mul, uzpow_one, Units.neg_smul, one_smul]
  calc
    _ = (a * ((c0 : A) + (c1 : A))) ᵍ⊗ₜ[R] ((b0 : B) * d) +
        (a * ((c0 : A) - (c1 : A))) ᵍ⊗ₜ[R] ((b1 : B) * d) := by
      simp only [mul_add, mul_sub, tmul, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, map_add, map_sub]
      abel
    _ = _ := by
      rw [hc]
      have hp : p c = (c0 : A) - (c1 : A) := p.parity_eq_proj_sub c
      rw [← hp]
      rfl

variable {p q}

/-- In supercommutative factors, homogeneous pure tensors commute with the sign
of their total degrees. The multiplication is the native Koszul multiplication. -/
theorem tmul_supercomm (S : SuperCommAlgebra R A) (U : SuperCommAlgebra R B)
    [GradedAlgebra S.parity.parityPiece] [GradedAlgebra U.parity.parityPiece]
    {i j k l : ZMod 2} (a : S.parity.parityPiece i) (b : U.parity.parityPiece j)
    (c : S.parity.parityPiece k) (d : U.parity.parityPiece l) :
    ((a : A) ᵍ⊗ₜ[R] (b : B) * (c : A) ᵍ⊗ₜ[R] (d : B) :
      S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece) =
      (-1 : ℤˣ) ^ ((i + j) * (k + l)) •
        ((c : A) ᵍ⊗ₜ[R] (d : B) * (a : A) ᵍ⊗ₜ[R] (b : B)) := by
  rw [tmul_coe_mul_coe_tmul, tmul_coe_mul_coe_tmul,
    S.mul_comm_of_mem a.property c.property, U.mul_comm_of_mem b.property d.property]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one k with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one l with rfl | rfl <;>
    simp [h11, tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- Components in supercommutative factors satisfy the total-degree sign law,
including sums of pure tensors. No cancellation of two is needed here. -/
theorem parityComponent_supercomm (S : SuperCommAlgebra R A) (U : SuperCommAlgebra R B)
    [GradedAlgebra S.parity.parityPiece] [GradedAlgebra U.parity.parityPiece]
    (i j k l : ZMod 2)
    (x y : S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece) :
    parityComponent S.parity U.parity i j x * parityComponent S.parity U.parity k l y =
      (-1 : ℤˣ) ^ ((i + j) * (k + l)) •
        (parityComponent S.parity U.parity k l y * parityComponent S.parity U.parity i j x) := by
  obtain ⟨x, rfl⟩ := (of R S.parity.parityPiece U.parity.parityPiece).surjective x
  obtain ⟨y, rfl⟩ := (of R S.parity.parityPiece U.parity.parityPiece).surjective y
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
          simpa only [parityComponent_tmul, GradedAlgebra.proj_apply] using
            tmul_supercomm S U (DirectSum.decompose S.parity.parityPiece a i)
              (DirectSum.decompose U.parity.parityPiece b j)
              (DirectSum.decompose S.parity.parityPiece c k)
              (DirectSum.decompose U.parity.parityPiece d l)
      | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz, smul_add]
  | add x z hx hz => simp only [map_add, add_mul, mul_add, hx, hz, smul_add]

/-- A total-even factorwise component is central in the Koszul tensor of
supercommutative factors with supplied parity gradings. -/
theorem parityComponent_central (S : SuperCommAlgebra R A) (U : SuperCommAlgebra R B)
    [GradedAlgebra S.parity.parityPiece] [GradedAlgebra U.parity.parityPiece]
    (i j : ZMod 2) (hij : i + j = 0)
    (x y : S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece) :
    parityComponent S.parity U.parity i j x * y =
      y * parityComponent S.parity U.parity i j x := by
  have h00 := parityComponent_supercomm S U i j 0 0 x y
  have h11 := parityComponent_supercomm S U i j 1 1 x y
  have h01 := parityComponent_supercomm S U i j 0 1 x y
  have h10 := parityComponent_supercomm S U i j 1 0 x y
  simp only [hij, zero_mul, uzpow_zero, one_smul] at h00 h11 h01 h10
  conv_lhs => rw [← parityComponent_sum S.parity U.parity y]
  conv_rhs => rw [← parityComponent_sum S.parity U.parity y]
  simp only [mul_add, add_mul, h00, h11, h01, h10]

/-- The native Koszul tensor of two supercommutative algebras over a commutative ring `R`,
with caller-supplied factor parity eigenspace gradings, equipped with factorwise
parity and the primitive supercommutativity laws. No cancellation or inverse of
two, or grading of the tensor's own parity eigenspaces, is required. -/
def superCommAlgebra (S : SuperCommAlgebra R A) (U : SuperCommAlgebra R B)
    [GradedAlgebra S.parity.parityPiece] [GradedAlgebra U.parity.parityPiece] :
    SuperCommAlgebra R (S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece) := by
  let e := fun x : S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece ↦
    parityComponent S.parity U.parity 0 0 x + parityComponent S.parity U.parity 1 1 x
  let o := fun x : S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece ↦
    parityComponent S.parity U.parity 0 1 x + parityComponent S.parity U.parity 1 0 x
  have hd (x) : e x + o x = x := parityComponent_sum S.parity U.parity x
  have hp (x) : parity S.parity U.parity x = e x - o x :=
    parity_eq_components S.parity U.parity x
  have he (x y) : e x * y = y * e x := by
    change (parityComponent S.parity U.parity 0 0 x +
      parityComponent S.parity U.parity 1 1 x) * y =
        y * (parityComponent S.parity U.parity 0 0 x +
          parityComponent S.parity U.parity 1 1 x)
    rw [add_mul, mul_add, parityComponent_central S U 0 0 (by decide),
      parityComponent_central S U 1 1 (by decide)]
  have ho (x y) : o x * o y = -(o y * o x) := by
    change (parityComponent S.parity U.parity 0 1 x +
      parityComponent S.parity U.parity 1 0 x) *
        (parityComponent S.parity U.parity 0 1 y +
          parityComponent S.parity U.parity 1 0 y) =
      -((parityComponent S.parity U.parity 0 1 y +
        parityComponent S.parity U.parity 1 0 y) *
          (parityComponent S.parity U.parity 0 1 x +
            parityComponent S.parity U.parity 1 0 x))
    have h01 := parityComponent_supercomm S U 0 1 0 1 x y
    have h10 := parityComponent_supercomm S U 0 1 1 0 x y
    have h11 := parityComponent_supercomm S U 1 0 0 1 x y
    have h00 := parityComponent_supercomm S U 1 0 1 0 x y
    simp only [zero_add, add_zero, one_mul, uzpow_one, Units.neg_smul,
      one_smul] at h01 h10 h11 h00
    simp only [add_mul, mul_add]
    rw [h01, h10, h11, h00]
    abel
  have ht (x y) : x * y = e y * x + o y * parity S.parity U.parity x := by
    calc
      x * y = (e x + o x) * (e y + o y) := congrArg₂ (· * ·) (hd x).symm (hd y).symm
      _ = e y * (e x + o x) + o y * (e x - o x) := by
        rw [add_mul, mul_add (e x) (e y) (o y), mul_add (o x) (e y) (o y),
          he x (e y), he x (o y), ← he y (o x), ho x y]
        simp only [mul_add, mul_sub]
        abel
      _ = e y * x + o y * parity S.parity U.parity x := by rw [hd, ← hp]
  refine
    { parity := parity S.parity U.parity
      involutive := parity_involutive S.parity U.parity S.involutive U.involutive
      even_central := ?_
      odd_anticomm := ?_ }
  · intro x hx y
    rw [ht, hx, ← add_mul, hd]
  · intro x y hx hy
    rw [ht, hx, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← hp, hy, neg_mul]

section UniversalProperty

variable (p q)
variable {C : Type z} [Ring C] [Algebra R C]
variable [GradedAlgebra (parity p q).parityPiece]

/-- The parity-preserving lift of two native graded maps into a supercommutative
`R`-algebra. The factor, tensor-parity and target eigenspace gradings are all
caller-supplied. Its underlying map is Mathlib's graded lift, sending
`a ⊗ b` to `f a * g b`. -/
def parityLift (V : SuperCommAlgebra R C)
    [GradedAlgebra V.parity.parityPiece]
    (f : p.parityPiece →ₐᵍ[R] V.parity.parityPiece)
    (g : q.parityPiece →ₐᵍ[R] V.parity.parityPiece) :
    (parity p q).parityPiece →ₐᵍ[R] V.parity.parityPiece := by
  let h : T →ₐ[R] C := lift p.parityPiece q.parityPiece f.toAlgHom g.toAlgHom
    (fun {i j} a b ↦ by
      have hfa : f.toAlgHom (a : A) ∈ V.parity.parityPiece i := f.map_mem a.property
      have hgb : g.toAlgHom (b : B) ∈ V.parity.parityPiece j := g.map_mem b.property
      simpa only [mul_comm i j] using V.mul_comm_of_mem hfa hgb)
  refine AlgHom.toParityGradedHom (parity p q) V.parity h ?_
  intro x
  obtain ⟨x, rfl⟩ := (of R p.parityPiece q.parityPiece).surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      change h (parity p q (a ᵍ⊗ₜ[R] b)) = V.parity (h (a ᵍ⊗ₜ[R] b))
      rw [parity_tmul]
      change f (p a) * g (q b) = V.parity (f a * g b)
      rw [f.map_parity, g.map_parity, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over a commutative ring `R`, with caller-supplied factor, tensor-parity and
target eigenspace gradings, the parity-preserving lift sends a pure tensor
`a ⊗ b` to `f a * g b`. -/
@[simp]
theorem parityLift_tmul (V : SuperCommAlgebra R C) [GradedAlgebra V.parity.parityPiece]
    (f : p.parityPiece →ₐᵍ[R] V.parity.parityPiece)
    (g : q.parityPiece →ₐᵍ[R] V.parity.parityPiece) (a : A) (b : B) :
    parityLift p q V f g (a ᵍ⊗ₜ[R] b) = f a * g b := rfl

/-- The left native inclusion `a ↦ a ⊗ 1` as a graded algebra map over `R`,
with caller-supplied factor and tensor-parity eigenspace gradings. -/
def parityIncludeLeft : p.parityPiece →ₐᵍ[R] (parity p q).parityPiece :=
  AlgHom.toParityGradedHom p (parity p q) (includeLeft p.parityPiece q.parityPiece)
    (fun a ↦ by simp [includeLeft_apply])

/-- The right native inclusion `b ↦ 1 ⊗ b` as a graded algebra map over `R`,
with caller-supplied factor and tensor-parity eigenspace gradings. -/
def parityIncludeRight : q.parityPiece →ₐᵍ[R] (parity p q).parityPiece :=
  AlgHom.toParityGradedHom q (parity p q) (includeRight p.parityPiece q.parityPiece)
    (fun b ↦ by simp [includeRight_apply])

/-- Maps from two parity-graded `R`-algebras into a supercommutative target
correspond to graded maps from their native Koszul tensor. The factor,
tensor-parity and target eigenspace gradings are all caller-supplied. The
forward map multiplies factor images; the inverse restricts along the native
left and right inclusions. All three carrier universes are independent. -/
def parityHomEquiv (V : SuperCommAlgebra R C) [GradedAlgebra V.parity.parityPiece] :
    ((p.parityPiece →ₐᵍ[R] V.parity.parityPiece) ×
      (q.parityPiece →ₐᵍ[R] V.parity.parityPiece)) ≃
        ((parity p q).parityPiece →ₐᵍ[R] V.parity.parityPiece) where
  toFun fg := parityLift p q V fg.1 fg.2
  invFun h := (h.comp (parityIncludeLeft p q), h.comp (parityIncludeRight p q))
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

end GradedTensorProduct
