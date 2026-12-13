/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Models
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-!
# A finite rotation in a complex coordinate plane, fixing the transverse factor
-/

public noncomputable section
open Set Metric Function Complex
open scoped ComplexConjugate
namespace Topology.DiskSymmetry
variable {E : Type*} [NormedAddCommGroup E]
local notation "V" => WithLp 2 (E × ℂ)
local notation "B" => closedBall (0 : V) 1

lemma replace_mem (p : B) {z : ℂ} (hz : ‖z‖ = ‖p.val.snd‖) :
    WithLp.toLp 2 (p.val.fst, z) ∈ closedBall (0 : V) 1 := by
  rw [mem_closedBall_zero_iff]; apply le_trans _ (mem_closedBall_zero_iff.mp p.property)
  apply le_of_eq; apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2]; change _ + ‖z‖^2 = _; rw [hz]; rfl

@[expose]
def inPlane (f : ℂ → ℂ) (hf : Continuous f) (hn : ∀ z, ‖f z‖ = ‖z‖) : C(B, B) where
  toFun p := ⟨WithLp.toLp 2 (p.val.fst, f p.val.snd), replace_mem p (hn _)⟩
  continuous_toFun := ((WithLp.prod_continuous_toLp 2 E ℂ).comp
    (((WithLp.continuous_fst ..).comp continuous_subtype_val).prodMk
      (hf.comp ((WithLp.continuous_snd ..).comp continuous_subtype_val)))).subtype_mk _

lemma inPlane_onto (f : ℂ → ℂ) (hf : Continuous f) (hn : ∀ z, ‖f z‖ = ‖z‖) (ho : Surjective f) :
    Surjective (inPlane (E := E) f hf hn) := by
  intro y; obtain ⟨z, e⟩ := ho y.val.snd
  exact ⟨⟨WithLp.toLp 2 (y.val.fst, z), replace_mem y ((hn z).symm.trans (congrArg norm e))⟩,
    Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext rfl e))⟩

private lemma squareSum_proper [NormedSpace ℝ E] [ProperSpace E] : ProperSpace V :=
  (WithLp.prod_lipschitzWith_ofLp 2 E ℂ).properSpace
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℂ).toHomeomorph.isProperMap

-- The quotient by the full orbit relation; no free-action hypothesis at the fixed axis.
private def byKernel {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] (r : X → X → Prop) (f : C(X, Y)) (ho : Surjective f)
    (ker : ∀ x y, f x = f y ↔ r x y) : Quot r ≃ₜ Y :=
  present r f ho (fun x y => (ker x y).mpr) (fun x y h => Quot.sound ((ker x y).mp h))

/-- **Cyclic rotations in one coordinate plane have a ball as orbit space.**
In the closed unit ball of the square-sum of a proper real normed space $E$ and $\mathbb C$,
keep the $E$ coordinate fixed and identify the complex coordinates under a rotation of order
$n\ge1$. The quotient is homeomorphic to the same ball. The forward map preserves the transverse
coordinate and the complex radius and multiplies the complex argument by $n$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.9 and 22.10, printed p. 121. The latter asks for a generalization. -/
def cyclicBall [NormedSpace ℝ E] [ProperSpace E] {n : ℕ} (hn : n ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Quot (fun x y : B => x.val.fst = y.val.fst ∧ ∃ j < n, y.val.snd = ζ ^ j * x.val.snd) ≃ₜ B := by
  have := squareSum_proper (E := E)
  let f := inPlane (E := E) (angular n) (continuous_angular n) (norm_angular n)
  refine byKernel _ f (inPlane_onto _ _ _ (angular_onto hn)) ?_; intro x y
  rw [← angular_fiber hn hζ]; constructor
  · intro e; have he := congrArg (fun p : B => WithLp.ofLp p.val) e
    change (x.val.fst, angular n x.val.snd) = (y.val.fst, angular n y.val.snd) at he
    exact (Prod.mk.inj he)
  · intro e; exact Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext e.1 e.2))

lemma cyclic_read [NormedSpace ℝ E] [ProperSpace E] {n : ℕ} (hn : n ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (x : B) : (cyclicBall hn hζ (Quot.mk _ x)).val =
      WithLp.toLp 2 (x.val.fst, angular n x.val.snd) := by
  simp only [cyclicBall, byKernel, present_read]; rfl

local notation "HB" => {p : B // 0 ≤ Complex.im (WithLp.snd (Subtype.val p))}

private def intoHalf (n : ℕ) : C(B, HB) :=
  let g := inPlane (E := E) (fold ∘ angular n) (fold_continuous.comp (continuous_angular n))
    (fun z => (fold_norm _).trans (norm_angular n z))
  ⟨fun p => ⟨g p, abs_nonneg _⟩, g.continuous.subtype_mk _⟩

private lemma ontoHalf {n : ℕ} (hn : n ≠ 0) : Surjective (intoHalf (E := E) n) := by
  intro y; obtain ⟨x, eq⟩ := angular_onto hn y.val.val.snd
  have hz : ‖x‖ = ‖y.val.val.snd‖ := (norm_angular n x).symm.trans (congrArg norm eq)
  refine ⟨⟨WithLp.toLp 2 (y.val.val.fst, x), replace_mem y.val hz⟩, Subtype.ext (Subtype.ext ?_)⟩
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl ((congrArg fold eq).trans (fold_fixed y.property))

/-- **Allowing conjugation as well as finite rotation gives a transverse half-ball.**
In the closed ball of the square-sum of a proper real normed space $E$ and $\mathbb C$, fix the
$E$ coordinate. Identify the points with complex coordinates $z$, $\zeta^j z$ or
$\zeta^j\overline z$, for a primitive $n$th root and $n\ge1$. The orbit space is homeomorphic to
the closed half-ball cut out by nonnegative imaginary coordinate.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.9 and 22.10, printed p. 121. The latter asks for a generalization. -/
def transverseHalf [NormedSpace ℝ E] [ProperSpace E] {n : ℕ} (hn : n ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : Quot (fun x y : B => x.val.fst = y.val.fst ∧
      ((∃ j < n, y.val.snd = ζ ^ j * x.val.snd) ∨ (∃ j < n, y.val.snd = ζ ^ j * conj x.val.snd))) ≃ₜ
      HB := by
  have := squareSum_proper (E := E)
  refine byKernel _ (intoHalf n) (ontoHalf hn) ?_; intro x y; rw [← folded_fiber hn hζ]; constructor
  · intro eq; have h := congrArg (fun p : HB => WithLp.ofLp p.val.val) eq
    change (x.val.fst, fold (angular n x.val.snd)) = (y.val.fst, fold (angular n y.val.snd)) at h
    exact Prod.mk.inj h
  · intro h; exact Subtype.ext (Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext h.1 h.2)))

lemma transverse_read [NormedSpace ℝ E] [ProperSpace E] {n : ℕ} (hn : n ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (x : B) : (transverseHalf hn hζ (Quot.mk _ x)).val.val =
    WithLp.toLp 2 (x.val.fst, fold (angular n x.val.snd)) := by
  simp only [transverseHalf, byKernel, present_read]; rfl

def transverseRound [NormedSpace ℝ E] : HB ≃ₜ B := by
  let l := Complex.imCLM.comp (WithLp.sndL 2 ℝ E ℂ)
  let c := WithLp.toLp 2 ((0 : E), ((1 / 2 : ℝ) : ℂ) * Complex.I)
  apply roundCut l c
  · norm_num [c]
  · norm_num [l, c, Complex.mul_im]

end Topology.DiskSymmetry
