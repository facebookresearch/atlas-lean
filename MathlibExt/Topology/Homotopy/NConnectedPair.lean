/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Path
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Connectivity of a pair of spaces

Degree zero concerns all path components of the ambient space, even those without a chosen
basepoint. In positive degree we test representatives directly: a nullhomotopy keeps the
marked point fixed and the whole boundary in the subspace, but need not fix the whole boundary.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 343–344
  and 346. Page numbers here are those of that edition.
-/

public section

open ContinuousMap Metric Set
open scoped unitInterval

namespace Topology

variable {X : Type*} [TopologicalSpace X]

local notation "Disk" k => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1))
local notation "Rim" k => (Set.ofPred fun z : Disk k ↦ ‖Subtype.val z‖ = 1)

/-- **An $n$-connected pair of spaces.** For a space $X$, a subspace $A$, and $n\ge 0$, the
pair is $n$-connected if every path component of $X$ meets $A$ and every relative homotopy
class in degrees $1\le i\le n$, at every basepoint in $A$, is the distinguished class. In
representatives, every disk map taking its boundary into $A$ is homotopic to the constant
at its marked boundary value, with that value fixed and the boundary remaining in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 343 and 346. -/
@[expose] def IsNConnectedPair (n : ℕ) (A : Set X) : Prop :=
  (∀ x : X, ∃ a : A, Joined a.val x) ∧
    ∀ (k : ℕ), k < n → ∀ (s : Rim (k + 1)) (f : C(Disk (k + 1), X)), MapsTo f (Rim (k + 1)) A →
      f.HomotopicWith (.const _ (f s)) (fun g ↦ MapsTo g (Rim (k + 1)) A ∧ g s = f s)

namespace IsNConnectedPair

variable {A : Set X} {m n : ℕ}

theorem of_le (h : IsNConnectedPair n A) (hm : m ≤ n) : IsNConnectedPair m A :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans_le hm)⟩

/-- **Zero-connectivity of a pair.** The pair $(X,A)$ is $0$-connected precisely when the
inclusion of $A$ induces a surjection on path components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 346. -/
theorem zero_iff : IsNConnectedPair 0 A ↔ Function.Surjective
    (TopCat.zerothHomotopyMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))) := by
  constructor
  · intro h c; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨a, ⟨p⟩⟩ := h.1 x
    exact ⟨.mk a, ZerothHomotopy.sound p⟩
  · intro h; refine ⟨fun x ↦ ?_, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    obtain ⟨c, hc⟩ := h (.mk x); obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact ⟨a, Quotient.exact (show ZerothHomotopy.mk a.val = .mk x from hc)⟩

-- A deformed disk that already lies in A contracts there to its marked value.
private noncomputable def contractDisk {k : ℕ} (s : Disk k) : C(I × Disk k, Disk k) := by
  let c (p : I × Disk k) := AffineMap.lineMap p.2.val s.val (p.1 : ℝ)
  have hc : Continuous c := by dsimp [c, AffineMap.lineMap_apply_module]; fun_prop
  exact ⟨fun p ↦ ⟨c p, (convex_closedBall _ _).lineMap_mem p.2.2 s.2 p.1.2⟩, hc.subtype_mk _⟩

/-- **A deformation retract gives connectivity in every degree.** If the identity on $X$ is
homotopic, fixing $A$ pointwise, to a map with image in $A$, then $(X,A)$ is $n$-connected
for every $n\ge 0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 346, for the relative disk criterion. -/
theorem of_homotopicRel (r : C(X, X)) (hr : ∀ x, r x ∈ A)
    (H : (ContinuousMap.id X).HomotopicRel r A) : IsNConnectedPair n A := by
  obtain ⟨H⟩ := H
  refine ⟨fun x ↦ ⟨⟨r x, hr x⟩, ⟨(H.toHomotopy.evalAt x).symm⟩⟩, ?_⟩
  intro k _ s f hf
  let g := r.comp f
  have hfix : g s = f s := (H.fst_eq_snd (hf s.2)).symm
  apply HomotopicWith.trans (g := g)
  · exact ⟨⟨H.toHomotopy.compContinuousMap f, fun t ↦
      ⟨fun z hz ↦ (H.eq_fst t (hf hz)) ▸ hf hz, H.eq_fst t (hf s.2)⟩⟩⟩
  · refine ⟨{ toContinuousMap := g.comp (contractDisk s.val)
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z; apply congrArg g; apply Subtype.ext; simp [contractDisk]
    · intro z; change g (contractDisk s.val (1, z)) = f s
      refine (congrArg g ?_).trans hfix; apply Subtype.ext; simp [contractDisk]
    · intro t; refine ⟨fun z _ ↦ hr _, ?_⟩
      change g (contractDisk s.val (t, s.val)) = f s
      refine (congrArg g ?_).trans hfix; apply Subtype.ext; simp [contractDisk]

theorem univ (n : ℕ) (X : Type*) [TopologicalSpace X] : IsNConnectedPair n (Set.univ : Set X) :=
  of_homotopicRel (ContinuousMap.id X) (fun _ ↦ trivial) (HomotopicRel.refl _)

private theorem norm_one_dim (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

-- The affine coordinate on the one-disk sends its two boundary points to the endpoints of I.
private noncomputable def intervalCoord : C(Disk 1, I) where
  toFun z := ⟨(z.val 0 + 1) / 2, by
    have h := abs_le.mp ((norm_one_dim z.val) ▸ mem_closedBall_zero_iff.mp z.2)
    constructor <;> linarith [h.1, h.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
      continuous_const).div_const _

private theorem intervalCoord_boundary {z : Disk 1} (hz : z ∈ Rim 1) :
    intervalCoord z = 0 ∨ intervalCoord z = 1 := by
  change ‖z.val‖ = 1 at hz; rw [norm_one_dim, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hz
  rcases hz with hz | hz
  · right; apply Subtype.ext; change (z.val 0 + 1) / 2 = 1; rw [hz]; norm_num
  · left; apply Subtype.ext; change (z.val 0 + 1) / 2 = 0; rw [hz]; norm_num

private noncomputable def endPoint (b : Bool) : Rim 1 := by
  let v := EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1)
  have hv : ‖v‖ = 1 := by cases b <;> simp [v, EuclideanSpace.single, PiLp.norm_single]
  exact ⟨⟨v, mem_closedBall_zero_iff.mpr hv.le⟩, hv⟩

-- A path in X from a to b is a one-disk map; evaluate its relative nullhomotopy at the right
-- endpoint to get a path in A from b to a. No lifting property is assumed of the inclusion.
theorem joined_of_joined_val (h : IsNConnectedPair (n + 1) A) {a b : A}
    (hp : Joined a.val b.val) : Joined a b := by
  obtain ⟨p⟩ := hp
  let f := p.toContinuousMap.comp intervalCoord
  have hl : f (endPoint false) = a.val := by
    apply Eq.trans _ p.source; apply congrArg p; apply Subtype.ext
    norm_num [intervalCoord, endPoint, EuclideanSpace.single, PiLp.single_apply]
  have hr : f (endPoint true) = b.val := by
    apply Eq.trans _ p.target; apply congrArg p; apply Subtype.ext
    norm_num [intervalCoord, endPoint, EuclideanSpace.single, PiLp.single_apply]
  have hf : MapsTo f (Rim 1) A := by
    intro z hz; change p (intervalCoord z) ∈ A
    rcases intervalCoord_boundary hz with he | he
    · simpa only [he, p.source] using a.2
    · simpa only [he, p.target] using b.2
  obtain ⟨H⟩ := h.2 0 (Nat.zero_lt_succ _) (endPoint false) f hf
  let q := H.toHomotopy.evalAt (endPoint true).val
  have hq (t : I) : q t ∈ A := (H.prop t).1 (endPoint true).2
  exact Joined.symm ⟨{ toFun t := ⟨q t, hq t⟩
                       continuous_toFun := q.continuous.subtype_mk hq
                       source' := Subtype.ext (q.source.trans hr)
                       target' := Subtype.ext (q.target.trans hl) }⟩

/-- **Positive connectivity gives a bijection on path components.** For an $n$-connected pair
$(X,A)$ with $n\ge 1$, inclusion induces a bijection between the path components of $A$ and
those of $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, Theorem 4.3, p. 344, for exactness, and p. 346 for connectivity of a
pair. The bijection on path components for a positively connected pair is deduced here. -/
theorem bijective_zerothHomotopyMap (h : IsNConnectedPair (n + 1) A) : Function.Bijective
    (TopCat.zerothHomotopyMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))) := by
  refine ⟨?_, zero_iff.mp (h.of_le (Nat.zero_le _))⟩
  intro c d hc
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective d
  exact Quotient.sound (h.joined_of_joined_val (Quotient.exact hc))

end IsNConnectedPair
end Topology
