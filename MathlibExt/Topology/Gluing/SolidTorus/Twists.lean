/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Boundary
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# Changing the marking by a homeomorphism of one solid torus
-/

public noncomputable section
open Metric CategoryTheory CategoryTheory.Limits.Types
namespace Topology.SolidTorusGluing
local notation "D" => closedBall (0 : ℂ) 1
local notation "V" => Circle × D
local notation "T" => Circle × Circle

/-- **A boundary change extending over the second solid torus preserves the glued space.**
Let $h,k$ be two boundary gluings. Suppose $e$ is a homeomorphism of the solid torus whose
restriction sends each right attaching point $h(p)$ to $k(p)$. The quotients are homeomorphic
by a map acting as the identity on the left copy and as $e$ on the right copy.

Source: Derived here for the boundary gluings posed as exercises in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.23 and 22.25, printed p. 123. -/
@[expose]
def changeRight (h k : T ≃ₜ T) (e : V ≃ₜ V)
    (he : ∀ p, e (rim (h p)) = rim (k p)) : Space h ≃ₜ Space k := by
  let F := (Homeomorph.refl V).sumCongr e
  apply Homeomorph.Quot.congr F; intro x y
  constructor
  · rintro ⟨p⟩
    change Pushout.Rel (↾rim) (↾(rim ∘ k)) (.inl (rim p)) (.inr (e (rim (h p))))
    rw [he]; exact Pushout.Rel.inl_inr p
  · intro H; have H' : ∀ {v w}, Pushout.Rel (↾rim) (↾(rim ∘ k)) v w →
        Pushout.Rel (↾rim) (↾(rim ∘ h)) (F.symm v) (F.symm w) := by
      rintro _ _ ⟨p⟩
      change Pushout.Rel (↾rim) (↾(rim ∘ h)) (.inl (rim p)) (.inr (e.symm (rim (k p))))
      rw [← he, e.symm_apply_apply]; exact Pushout.Rel.inl_inr p
    simpa using H' H

lemma change_left (h k : T ≃ₜ T) (e : V ≃ₜ V) (he : ∀ p, e (rim (h p)) = rim (k p)) (x : V) :
    changeRight h k e he (left h x) = left k x := by rfl
lemma change_right (h k : T ≃ₜ T) (e : V ≃ₜ V) (he : ∀ p, e (rim (h p)) = rim (k p)) (x : V) :
    changeRight h k e he (right h x) = right k (e x) := by rfl

-- Longitude-dependent rotation of a meridian disk. The core is pointwise fixed.
private def turn (n : ℤ) (p : V) : V :=
  (p.1, ⟨((p.1 ^ n : Circle) : ℂ) * p.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.mp p.2.property⟩)
private lemma cont_turn (n : ℤ) : Continuous (turn n) := by unfold turn; fun_prop

@[expose]
def shear (n : ℤ) : T ≃ₜ T where
  toFun p := (p.1, p.1 ^ n * p.2)
  invFun p := (p.1, p.1 ^ (-n) * p.2)
  left_inv p := by simp [zpow_neg, ← mul_assoc]
  right_inv p := by simp [zpow_neg, ← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def twist (n : ℤ) : V ≃ₜ V where
  toFun := turn n
  invFun := turn (-n)
  left_inv p := by
    refine Prod.ext rfl ?_; apply Subtype.ext; change _ * (_ * p.2.val) = p.2.val
    rw [← mul_assoc, ← Circle.coe_mul]; simp [turn, zpow_neg]
  right_inv p := by
    refine Prod.ext rfl ?_; apply Subtype.ext; change _ * (_ * p.2.val) = p.2.val
    rw [← mul_assoc, ← Circle.coe_mul]; simp [turn, zpow_neg]
  continuous_toFun := cont_turn n
  continuous_invFun := cont_turn (-n)

/-- **Integer meridian-disk twists preserve the homeomorphism type of every such gluing.**
For any integer $n$, postcomposing a boundary identification $h$ with
$(u,v)\mapsto(u,u^n v)$ does not change the homeomorphism type of the two-solid-torus gluing.

Source: Derived here for the boundary gluings posed as exercises in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problems 22.23 and 22.25, printed p. 123. -/
def twisted (h : T ≃ₜ T) (n : ℤ) : Space h ≃ₜ Space (h.trans (shear n)) :=
  changeRight _ _ (twist n) (fun _ => by rfl)

lemma twist_core (h : T ≃ₜ T) (n : ℤ) (u : Circle) :
    twisted h n (right h (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      right (h.trans (shear n)) (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  change right _ (turn n _) = _
  congr 1; refine Prod.ext rfl ?_; apply Subtype.ext; exact mul_zero _

end Topology.SolidTorusGluing
