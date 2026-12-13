/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Cylinder
public import MathlibExt.Topology.Homotopy.ConeSuspension
import Mathlib.Tactic

/-!
# Identifying the two poles of the unreduced suspension
-/

public noncomputable section
open Set Topology OnePoint MetaMathlibExt
open scoped unitInterval
namespace PinchedSuspension

-- Identify two specified points and no other points, using the kernel of a single update.
def identify {Y : Type*} (a b : Y) : Setoid Y := by
  classical exact Setoid.ker (Function.update id b a)
lemma identify_iff {Y : Type*} (a b x y : Y) : identify a b x y ↔ x = y ∨
    (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
  classical
  change Function.update id b a x = Function.update id b a y ↔ _
  by_cases h : x = b <;> by_cases k : y = b <;> simp_all [Function.update, eq_comm]

variable {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
variable (q : C(K × I, Y)) (a b : Y)

@[expose]
def ends (q : C(K × I, Y)) : Prop := ∀ z w, q z = q w ↔
  z = w ∨ (z.2 = w.2 ∧ (z.2 = 0 ∨ z.2 = 1))

lemma merged_kernel (hq : ends q) (h0 : ∀ k, q (k, 0) = a) (h1 : ∀ k, q (k, 1) = b)
    (z w : K × I) : identify a b (q z) (q w) ↔ z = w ∨
      (z.2 = 0 ∨ z.2 = 1) ∧ (w.2 = 0 ∨ w.2 = 1) := by
  have pole (p : K × I) : q p = a ∨ q p = b ↔ p.2 = 0 ∨ p.2 = 1 := by
    rcases p with ⟨k,t⟩; rw [← h0 k, ← h1 k, hq, hq]; simp; tauto
  rw [identify_iff, pole, pole, hq]; rcases z with ⟨k,t⟩; rcases w with ⟨l,u⟩
  by_cases e : t = u <;> simp [e]

section Compact
variable [T2Space K] [CompactSpace K] [Nonempty K]
private def glued (s : Setoid Y) : C(K × I, Quotient s) :=
  (⟨Quotient.mk s, continuous_quotient_mk'⟩ : C(Y, Quotient s)).comp q

def coordinates (hq : IsQuotientMap q) (s : Setoid Y) (hs : ∀ z w, s (q z) (q w) ↔
    z = w ∨ (z.2 = 0 ∨ z.2 = 1) ∧ (w.2 = 0 ∨ w.2 = 1)) :
    Quotient s ≃ₜ OnePoint (K × Ioo (0 : ℝ) 1) :=
  let hg : IsQuotientMap (glued q s) := isQuotientMap_quotient_mk'.comp hq
  hg.homeomorph.symm.trans <| (Homeomorph.Quotient.congrRight (r := Setoid.ker (glued q s))
    (r' := Setoid.ker (cap K)) fun z w =>
      Quotient.eq.trans ((hs z w).trans (cap_ker K z w).symm)).trans
    (cap_quotient K).homeomorph

lemma coordinates_mk (hq : IsQuotientMap q) (s : Setoid Y) (hs) (z : K × I) :
    coordinates q hq s hs (Quotient.mk s (q z)) = cap K z := by
  let hg : IsQuotientMap (glued q s) := isQuotientMap_quotient_mk'.comp hq
  have e : hg.homeomorph.symm (Quotient.mk s (q z)) = Quotient.mk _ z :=
    hg.homeomorph.symm_apply_eq.mpr rfl
  unfold coordinates; simp only [Homeomorph.trans_apply]; rw [e]; rfl

end Compact

-- Use the existing cylinder quotient topology locally.
local instance {X : Type*} [TopologicalSpace X] : TopologicalSpace (Suspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (suspensionSetoid X)))

def slice : C(K × I, Suspension K) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
private lemma slice_quot : IsQuotientMap (slice (K := K)) := isQuotientMap_quotient_mk'
private lemma slice_ends : ends (slice (K := K)) := by
  intro z w; change Quotient.mk (suspensionSetoid K) z = ⟦w⟧ ↔ _; rw [Quotient.eq]
  change (z = w ∨ z.2.val = 0 ∧ w.2.val = 0 ∨ z.2.val = 1 ∧ w.2.val = 1) ↔ _
  have ev (t : I) : (t.val = 0 ↔ t = 0) ∧ (t.val = 1 ↔ t = 1) :=
    ⟨⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩,
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩⟩
  rw [(ev _).1, (ev _).1, (ev _).2, (ev _).2]; constructor
  · rintro (e | ⟨a,b⟩ | ⟨a,b⟩)
    exacts [.inl e, .inr ⟨a.trans b.symm, .inl a⟩, .inr ⟨a.trans b.symm, .inr a⟩]
  · rintro (e | ⟨e,a | b⟩)
    exacts [.inl e, .inr (.inl ⟨a,e.symm.trans a⟩), .inr (.inr ⟨b,e.symm.trans b⟩)]

variable (k : K)
private lemma pole0 (u : K) : slice (u,0) = slice (k,0) :=
  (slice_ends _ _).mpr (Or.inr ⟨rfl,.inl rfl⟩)
private lemma pole1 (u : K) : slice (u,1) = slice (k,1) :=
  (slice_ends _ _).mpr (Or.inr ⟨rfl,.inr rfl⟩)

variable [T2Space K] [CompactSpace K] [Nonempty K]

/-- **The one-point compactification of a cylinder is its suspension with the poles identified.**
For nonempty compact Hausdorff $K$, identifying just the two poles of its unreduced suspension
produces a space homeomorphic to the one-point compactification of $K\times\mathbb R$.

Source: Derived here for the compactifications posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1, 3), printed p. 102. -/
def cylinderHomeomorph : Quotient (identify (slice (k,0)) (slice (k,1))) ≃ₜ OnePoint (K × ℝ) :=
  (coordinates slice slice_quot _
    (merged_kernel slice _ _ slice_ends (pole0 k) (pole1 k))).trans
      ((Homeomorph.refl K).prodCongr realHeight.symm).onePointCongr

lemma cylinder_finite (x : K) (r : ℝ) :
    cylinderHomeomorph k ⟦slice (x,time (realHeight r))⟧ = ↑(x,r) := by
  unfold cylinderHomeomorph; rw [Homeomorph.trans_apply, coordinates_mk, cap_finite]
  change OnePoint.some (x,realHeight.symm (realHeight r)) = _; rw [Homeomorph.symm_apply_apply]
lemma cylinder_infty : cylinderHomeomorph k ⟦slice (k,0)⟧ = ∞ := by
  unfold cylinderHomeomorph
  rw [Homeomorph.trans_apply, coordinates_mk, cap_end K (Or.inl rfl)]; rfl

end PinchedSuspension
