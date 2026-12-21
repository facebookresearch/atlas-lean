/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Line
import Mathlib.Tactic

/-!
# The opposite-weight real action and its zero fiber
-/

public noncomputable section
open Set Function Topology
namespace Topology.ReciprocalScaling

/-- **Reciprocal scaling.** A nonzero real $t$ sends $(x,y)$ to $(tx,t^{-1}y)$. -/
scoped instance scaling : SMul ℝˣ (ℝ × ℝ) := ⟨fun t p => (t.val*p.1,(↑t⁻¹ : ℝ)*p.2)⟩

open scoped Topology.ReciprocalScaling

/-- **The reciprocal scaling action.** The action of the nonzero reals on the plane by
$t\cdot(x,y)=(tx,t^{-1}y)$. -/
scoped instance reciprocal : MulAction ℝˣ (ℝ × ℝ) where
  one_smul p := by change ((↑(1 : ℝˣ) : ℝ)*p.1,(↑(1 : ℝˣ)⁻¹ : ℝ)*p.2) = p; simp
  mul_smul a b p := by
    change ((↑(a*b) : ℝ)*p.1,(↑(a*b)⁻¹ : ℝ)*p.2) =
      (a.val*(b.val*p.1),(↑a⁻¹ : ℝ)*((↑b⁻¹ : ℝ)*p.2)); simp [mul_assoc,mul_left_comm]

lemma action_read (t : ℝˣ) (x y : ℝ) : t • (x,y) = ((t : ℝ)*x,(↑t⁻¹ : ℝ)*y) := rfl

/-- **Continuity of the reciprocal scaling action.** The map $(t,(x,y))\mapsto(tx,t^{-1}y)$ is
jointly continuous. -/
scoped instance continuous_reciprocal : ContinuousSMul ℝˣ (ℝ × ℝ) := by
  constructor; exact ((Units.continuous_val.comp continuous_fst).mul
    (continuous_fst.comp continuous_snd)).prodMk ((Units.continuous_coe_inv.comp continuous_fst).mul
    (continuous_snd.comp continuous_snd))

/-- **Orbit space of the plane.** The quotient of $\mathbb R^2$ by the orbit relation of reciprocal
scaling, with the quotient topology. -/
abbrev Orbit := Quotient (MulAction.orbitRel ℝˣ (ℝ × ℝ))

/-- **Orbit of a point.** The class $[(x,y)]$ in the orbit space. -/
@[expose]
def label (x y : ℝ) : Orbit := Quotient.mk _ (x,y)

lemma labels (x y u v : ℝ) : label x y = label u v ↔ ∃ t : ℝˣ,
    (t : ℝ)*u = x ∧ (↑t⁻¹ : ℝ)*v = y := by
  rw [label,label,Quotient.eq]; change (∃ t : ℝˣ, t • (u,v) = (x,y)) ↔ _
  simp only [action_read,Prod.mk.injEq]

/-- **The product and the two vanishing coordinates classify reciprocal scaling orbits.**
For $(x,y)\mapsto(tx,t^{-1}y)$ with arbitrary nonzero real $t$, each nonzero product labels
one orbit, including both branches of its hyperbola. Product zero has three orbits: the two
punctured coordinate axes and the fixed origin.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
The exercise concerns the line, not this plane action. -/
theorem plane_orbits (x y u v : ℝ) : label x y = label u v ↔
    x*y = u*v ∧ (x = 0 ↔ u = 0) ∧ (y = 0 ↔ v = 0) := by
  rw [labels]; constructor
  · rintro ⟨t,rfl,rfl⟩; refine ⟨?_,by simp,by simp⟩
    calc (t.val*u)*(↑t⁻¹*v) = (t.val*(↑t⁻¹ : ℝ))*(u*v) := by ring
      _ = _ := by simp
  · rintro ⟨e,h,k⟩; by_cases hu : u = 0
    · obtain rfl := hu; obtain rfl := h.mpr rfl; by_cases hv : v = 0
      · obtain rfl := hv; obtain rfl := k.mpr rfl; exact ⟨1,by simp⟩
      · have hy := mt k.mp hv; refine ⟨(Units.mk0 (y/v) (div_ne_zero hy hv))⁻¹,by simp,?_⟩
        simp [div_mul_cancel₀ _ hv]
    · have hx := mt h.mp hu; refine ⟨Units.mk0 (x/u) (div_ne_zero hx hu),div_mul_cancel₀ _ hu,?_⟩
      change (x/u)⁻¹*v = y; field_simp; linarith

lemma isotropy (x y : ℝ) : MulAction.stabilizer ℝˣ (x,y) =
    if x = 0 ∧ y = 0 then ⊤ else ⊥ := by
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h; ext t; simp [MulAction.mem_stabilizer_iff,action_read]
  · ext t; change (t • (x,y) = (x,y)) ↔ t = 1
    constructor
    · intro e; rw [action_read,Prod.mk.injEq] at e; by_cases hx : x = 0
      · have hy : y ≠ 0 := fun z => h ⟨hx,z⟩
        have k : t⁻¹ = 1 := Units.ext (mul_right_cancel₀ hy (e.2.trans (one_mul y).symm))
        simpa using k
      · exact Units.ext (mul_right_cancel₀ hx (e.1.trans (one_mul x).symm))
    · rintro rfl; exact one_smul _ _

/-- **Product of coordinates on orbits.** The map $[(x,y)]\mapsto xy$, well defined because the
product is constant on orbits. -/
@[expose]
def product : Orbit → ℝ := Quotient.lift (fun p : ℝ × ℝ => p.1*p.2)
  (fun a b h => ((plane_orbits a.1 a.2 b.1 b.2).mp (Quotient.sound h)).1)

lemma product_read (x y : ℝ) : product (label x y) = x*y := rfl
lemma product_continuous : Continuous product := continuous_coinduced_dom.mpr
  (continuous_fst.mul continuous_snd)

end Topology.ReciprocalScaling
