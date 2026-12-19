/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.SupportIdealCube.Extension
public import MathlibExt.Topology.Compactification.SupportIdealCube.Obstruction
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# The canonical comparison to the Boolean cube
-/

public noncomputable section

open Set Function Filter Topology Order
open scoped Topology
namespace Topology.SupportIdealCube

variable {A : Type*}
local notation "B" => A → Bool
local notation "X(" J ")" => {x : B // x ⁻¹' singleton true ∈ J}

open unitInterval
abbrev comparison (J : Order.Ideal (Set A)) : StoneCech X(J) → B :=
  stoneCechExtend continuous_subtype_val
variable {J : Order.Ideal (Set A)}
lemma unit_value (p : X(J)) : comparison J (stoneCechUnit p) = p.val :=
  stoneCechExtend_stoneCechUnit ..
lemma comparison_cont : Continuous (comparison J) := continuous_stoneCechExtend _
lemma onto (fin : AdmitsFinite J) : Surjective (comparison J) := by
  have cl := (isCompact_range (comparison_cont (J := J))).isClosed
  have sub : range (Subtype.val : X(J) → B) ⊆ range (comparison J) := by
    rintro _ ⟨p, rfl⟩; exact ⟨stoneCechUnit p, unit_value p⟩
  exact fun x => cl.closure_subset_iff.mpr sub (dense_core fin x)

lemma injective_above (all : AdmitsCountable J) : Injective (comparison J) := by
  intro x y eq; by_contra ne
  obtain ⟨g, c, gx, gy⟩ := CompletelyRegularSpace.completely_regular x {y} isClosed_singleton ne
  let f : C(X(J), I) := ⟨_, c.comp continuous_stoneCechUnit⟩
  obtain ⟨_, _, G, _, extn, _⟩ := metric_extension all f
  have e : g = G ∘ comparison J := stoneCech_hom_ext c (G.continuous.comp comparison_cont) (by
    funext p; change g (stoneCechUnit p) = G (comparison J (stoneCechUnit p))
    rw [unit_value]; exact (extn p).symm)
  have eq' := (congrFun e x).trans ((congrArg G eq).trans (congrFun e y).symm)
  exact zero_ne_one (α := I) (gx.symm.trans (eq'.trans (gy (mem_singleton y))))

lemma not_homeo (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) :
    ¬ IsHomeomorph (comparison J) := by
  intro h; obtain ⟨g, fail⟩ := (obstructions fin bad).2
  refine fail ⟨⟨_, (continuous_stoneCechExtend g.continuous).comp h.homeomorph.symm.continuous⟩, ?_⟩
  intro p; change stoneCechExtend g.continuous (h.homeomorph.symm p.val) = _
  rw [← unit_value p]
  exact (congrArg (stoneCechExtend g.continuous) (h.homeomorph.symm_apply_apply _)).trans
    (stoneCechExtend_stoneCechUnit g.continuous p)

/-- **Countable support admission characterizes the marked Stone–Čech comparison.**
Let the support ideal contain all finite sets. The canonical map from the Stone–Čech
compactification of its supported subspace to the full cube is surjective, sends every unit
point to its original bit function, and is a homeomorphism if and only if the ideal contains
every countable set of coordinates.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem comparison_criterion (fin : AdmitsFinite J) : Surjective (comparison J) ∧
    (∀ p : X(J), comparison J (stoneCechUnit p) = p.val) ∧
    (IsHomeomorph (comparison J) ↔ AdmitsCountable J) := by
  refine ⟨onto fin, unit_value, ⟨fun h => of_not_not fun bad => not_homeo fin bad h, fun h => ?_⟩⟩
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨comparison_cont, injective_above h, onto fin⟩

/-- **Boundedness of every continuous real observation detects the same countable supports.**
Assume the ideal contains all finite sets. Every continuous real-valued function on the
supported subspace has bounded range if and only if the ideal contains every countable
coordinate set.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20′4, 20.G–H and 20.15, printed p. 109, for context on binary product topologies only.
The ideal-level statement here is derived. -/
theorem bounded_criterion (fin : AdmitsFinite J) :
    (∀ f : C(X(J), ℝ), Bornology.IsBounded (range f)) ↔ AdmitsCountable J := by
  constructor
  · intro h; by_contra bad; obtain ⟨f, no⟩ := (obstructions fin bad).1
    exact no (isBounded_iff_bddBelow_bddAbove.mp (h f)).2
  · intro h f; obtain ⟨_, _, G, _, extn, _⟩ := metric_extension h f
    apply (isCompact_range G.continuous).isBounded.subset; rintro _ ⟨p, rfl⟩; exact ⟨p.val, extn p⟩

end Topology.SupportIdealCube
