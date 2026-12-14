/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.RemainderLift.Chart
import Mathlib.Tactic

/-!
# Prescribing the two marked actions
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace OnePoint
open scoped Topology OnePoint symmDiff
namespace Topology.VietorisLift

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
local notation "H" => Compacts (OnePoint D)
local notation "B" => D → Bool

/-- **The isolated hyperspace points are exactly the labels without infinity.**
For an infinite discrete base, the singleton of a compact set is open in the Vietoris
hyperspace if and only if that compact set excludes infinity. Thus the infinity-containing
compact sets are intrinsically distinguished by nonisolation.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Jx–Kx, printed p. 102, for the base one-point compactification only.
The hyperspace statement here is derived. -/
theorem isolated_iff [Infinite D] (K : H) : IsOpen ({K} : Set H) ↔ (∞ : OnePoint D) ∉ K := by
  rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
  · exact iff_of_true (label_open F) (inf_label F)
  · refine iff_of_false (fun op => ?_) (fun no => no (inf_anchor b))
    obtain ⟨F, eq⟩ := (marks (D := D)).1.exists_mem_open op (singleton_nonempty _)
    exact disjoint_marks F b eq

private def model : (Finset D ⊕ B) ≃ H := Equiv.ofBijective (Sum.elim label anchor) (by
  constructor
  · intro x y; cases x with
    | inl F => cases y with
               | inl G => exact fun e => congrArg Sum.inl (label_inj e)
               | inr b => exact fun e => (disjoint_marks F b e).elim
    | inr b => cases y with
               | inl F => exact fun e => (disjoint_marks F b e.symm).elim
               | inr c => exact fun e => congrArg Sum.inr (anchor_inj e)
  · intro K; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨.inl F, rfl⟩
    · exact ⟨.inr b, rfl⟩)

noncomputable def act (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) : Equiv.Perm H :=
  model.symm.trans ((π.sumCongr h.toEquiv).trans model)
lemma act_label (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (F : Finset D) :
    act h π (label F) = label (π F) := by
  change model (((π.sumCongr h.toEquiv) (model.symm (model (.inl F))))) = _
  rw [Equiv.symm_apply_apply]; rfl
lemma act_anchor (h : B ≃ₜ B) (π : Equiv.Perm (Finset D)) (b : B) :
    act h π (anchor b) = anchor (h b) := by
  change model (((π.sumCongr h.toEquiv) (model.symm (model (.inr b))))) = _
  rw [Equiv.symm_apply_apply]; rfl

abbrev errors (h : B → B) (π : Finset D → Finset D) (d : D) := {F | bits (π F) d ≠ h (bits F) d}

lemma necessary {h : B ≃ₜ B} {π : Equiv.Perm (Finset D)} (c : Continuous (act h π)) (d : D) :
    (errors h π d).Finite := by
  let g (K : H) := readBits (act h π K) d
  let f (K : H) := h (readBits K) d
  have cg : Continuous g := (continuous_apply d).comp (read_cont.comp c)
  have cf : Continuous f := (continuous_apply d).comp (h.continuous.comp read_cont)
  have cl : IsClosed {K : H | g K ≠ f K} := by
    exact (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage (cg.prodMk cf)
  have away (b : B) : anchor b ∉ {K : H | g K ≠ f K} := by simp [g, f, act_anchor, read_anchor]
  apply (finite_off _ cl away).subset; intro F e
  change readBits (act h π (label F)) d ≠ h (readBits (label F)) d
  rwa [act_label, read_label, read_label]

lemma sufficient {h : B ≃ₜ B} {π : Equiv.Perm (Finset D)} (finite : ∀ d, (errors h π d).Finite) :
    Continuous (act h π) := by
  classical
  apply closed_chart.1.isEmbedding.continuous_iff.mpr
  apply Continuous.prodMk
  · apply continuous_pi; intro d
    let S := label '' errors h π d
    have cl : IsClopen S := by
      refine ⟨((finite d).image _).isClosed, ?_⟩
      have u : S = ⋃ F ∈ errors h π d, {label F} := by ext x; simp [S, eq_comm]
      rw [u]; exact isOpen_biUnion fun F _ => label_open F
    let f (K : H) := h (readBits K) d
    have cf : Continuous f := (continuous_apply d).comp (h.continuous.comp read_cont)
    have eq : (fun K => readBits (act h π K) d) = S.piecewise (fun K => !(f K)) f := by
      funext K; rcases either_label K with ⟨F, rfl⟩ | ⟨b, rfl⟩
      · rw [act_label, read_label]; simp only [S, piecewise, label_inj.mem_set_image, f, read_label]
        by_cases e : bits (π F) d = h (bits F) d
        · simp [errors, e]
        · have no : bits (π F) d = !(h (bits F) d) := by
            cases a : bits (π F) d <;> cases b : h (bits F) d <;> simp_all
          simp [errors, no]
      · have out : anchor b ∉ S := fun ⟨F, _, bad⟩ => disjoint_marks F b bad
        simp [piecewise, out, f, act_anchor, read_anchor]
    rw [eq]; exact Continuous.piecewise (by simp [cl.frontier_eq])
      ((show Continuous Bool.not from continuous_of_discreteTopology).comp cf) cf
  · apply continuous_pi; intro F
    have eq : (fun K => tag F (act h π K)) = tag (π.symm F) := by
      funext K; apply Bool.eq_iff_iff.mpr; rw [tag_true, tag_true]
      have v : act h π (label (π.symm F)) = label F := by rw [act_label, π.apply_symm_apply]
      exact v ▸ (act h π).injective.eq_iff
    rw [eq]; exact tag_cont _

end Topology.VietorisLift
