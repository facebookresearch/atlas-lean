/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Gluing.SolidTorus.Boundary
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Analysis.Normed.Module.Ball.Action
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

Source: The change-of-attaching-map principle is posed as a problem in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.N, printed p. 123. The actions on the two marked solid tori are derived here. -/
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
@[expose]
def shear (n : ℤ) : T ≃ₜ T where
  toEquiv := Equiv.prodCongrRight fun u : Circle => Equiv.mulLeft (u ^ n)
  continuous_toFun := by change Continuous fun p : T => (p.1, p.1 ^ n * p.2); fun_prop
  continuous_invFun := by change Continuous fun p : T => (p.1, (p.1 ^ n)⁻¹ * p.2); fun_prop

private def twist (n : ℤ) : V ≃ₜ V where
  toEquiv := Equiv.prodCongrRight fun u : Circle =>
    MulAction.toPerm (show sphere (0 : ℂ) 1 from u ^ n)
  continuous_toFun := by
    change Continuous fun p : V => (p.1, (show sphere (0 : ℂ) 1 from p.1 ^ n) • p.2)
    have c : Continuous (fun p : V => (show sphere (0 : ℂ) 1 from p.1 ^ n)) :=
      (continuous_fst.zpow n : Continuous fun p : V => p.1 ^ n)
    exact continuous_fst.prodMk (c.smul continuous_snd)
  continuous_invFun := by
    change Continuous fun p : V => (p.1, (show sphere (0 : ℂ) 1 from (p.1 ^ n)⁻¹) • p.2)
    have c : Continuous (fun p : V => (show sphere (0 : ℂ) 1 from (p.1 ^ n)⁻¹)) :=
      (continuous_fst.zpow n : Continuous fun p : V => p.1 ^ n).inv
    exact continuous_fst.prodMk (c.smul continuous_snd)

/-- **Integer meridian-disk twists preserve the homeomorphism type of every such gluing.**
For any integer $n$, postcomposing a boundary identification $h$ with
$(u,v)\mapsto(u,u^n v)$ does not change the homeomorphism type of the two-solid-torus gluing.

Source: The change-of-attaching-map principle is posed as a problem in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.N, printed p. 123. The integer disk-twist specialization is derived here. -/
def twisted (h : T ≃ₜ T) (n : ℤ) : Space h ≃ₜ Space (h.trans (shear n)) :=
  changeRight _ _ (twist n) (fun _ => by rfl)

lemma twist_core (h : T ≃ₜ T) (n : ℤ) (u : Circle) :
    twisted h n (right h (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      right (h.trans (shear n)) (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  change right _ ((twist n) _) = _
  congr 1; refine Prod.ext rfl ?_; apply Subtype.ext; exact mul_zero _

end Topology.SolidTorusGluing
