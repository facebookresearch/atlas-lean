/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Local
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# The stabilizer quotient and the subspace orbit
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalTorus

local notation "T" => UnitAddCircle × UnitAddCircle

/-- **The flow of slope `a` on the torus**: `t : ℝ` acts by $z \mapsto$ `winding a t` $+ z$. -/
abbrev flow (a : ℝ) : AddAction ℝ T := AddAction.compHom T (winding a)
/-- **The orbit of `z` under `flow a`.** -/
abbrev orbit (a : ℝ) (z : T) := @AddAction.orbit ℝ T (flow a).toAddSemigroupAction.toVAdd z
/-- **The stabilizer of `z` under `flow a`**, a subgroup of `ℝ`. -/
abbrev stab (a : ℝ) (z : T) := @AddAction.stabilizer ℝ T _ (flow a) z

lemma action_cont (a : ℝ) : @ContinuousVAdd ℝ T (flow a).toAddSemigroupAction.toVAdd _ _ := by
  apply @ContinuousVAdd.mk ℝ T (flow a).toAddSemigroupAction.toVAdd _ _
  change Continuous (fun p : ℝ × T => winding a p.1 + p.2)
  exact ((cont_winding a).comp continuous_fst).add continuous_snd

lemma returning_times (a : ℝ) (z : T) {U : Set T} (h : U ∈ 𝓝 z) :
    {t : ℝ | ∃ p ∈ U, winding a t+p ∈ U}.Infinite := by
  have c := ((cont_winding a).add (continuous_const (y := z))).tendsto 0
  have h0 : {t : ℝ | winding a t+z ∈ U} ∈ 𝓝 0 := c (by simpa using h)
  exact (infinite_of_mem_nhds (0:ℝ) h0).mono fun _ ht => ⟨z,mem_of_mem_nhds h,ht⟩

lemma orbit_test (a : ℝ) (z w : T) : w ∈ orbit a z ↔ w-z ∈ leaf a := by
  change (∃ t, winding a t + z = w) ↔ ∃ t, winding a t = w-z
  exact exists_congr fun _ => eq_sub_iff_add_eq.symm

lemma stab_bot {a : ℝ} (ha : Irrational a) (z : T) : stab a z = ⊥ := by
  ext t; change winding a t + z = z ↔ t = 0; rw [add_eq_right,← (winding a).map_zero]
  exact (winding_inj ha).eq_iff

/-- **The homeomorphism from `leaf a` to `orbit a z` given by adding `z`.** -/
def translate (a : ℝ) (z : T) : leaf a ≃ₜ orbit a z :=
  (Homeomorph.addRight z).subtype (fun x => by
    change x ∈ leaf a ↔ x+z ∈ orbit a z; rw [orbit_test,add_sub_cancel_right])

lemma translate_read (a : ℝ) (z : T) (p : leaf a) : (translate a z p).val = p.val+z := by rfl

lemma coset_line {a : ℝ} (ha : Irrational a) (z : T) : Nonempty ((ℝ ⧸ stab a z) ≃ₜ ℝ) := by
  rw [stab_bot ha z]; exact ⟨Homeomorph.quotientTrivial _ (fun x y h => by
    have eq := QuotientAddGroup.leftRel_apply.mp h
    change -x+y = 0 at eq; linarith)⟩

/-- **For an irrational torus flow the stabilizer quotient is not homeomorphic to the orbit.**
For the continuous real translation action in direction $(1,a)$ on the Hausdorff two-torus,
with $a$ irrational, every stabilizer quotient is a real line. Each orbit with its subspace
topology is path connected but not locally connected. Thus no homeomorphism exists between
the stabilizer quotient and the orbit, whether or not it respects their natural parametrization.

Source: Finding such a Hausdorff action with non-homeomorphic spaces is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158.
The choice of example is derived here; 29.1x(6), p. 157 describes the torus flow. -/
theorem no_homeomorphism {a : ℝ} (ha : Irrational a) (z : T) :
    Nonempty ((ℝ ⧸ stab a z) ≃ₜ ℝ) ∧ PathConnectedSpace (orbit a z) ∧
    ¬ LocallyConnectedSpace (orbit a z) ∧ IsEmpty ((ℝ ⧸ stab a z) ≃ₜ orbit a z) := by
  obtain ⟨e⟩ := coset_line ha z; have hl := leaf_topology ha
  have := hl.1; have pc := (translate a z).pathConnectedSpace
  have nonlc : ¬ LocallyConnectedSpace (orbit a z) :=
    fun _ => hl.2 (translate a z).locallyConnectedSpace
  refine ⟨⟨e⟩,pc,nonlc,⟨fun h => nonlc ?_⟩⟩
  exact (h.symm.trans e).locallyConnectedSpace

end Topology.IrrationalTorus
