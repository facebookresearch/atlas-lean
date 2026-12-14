/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Forward
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# A Cauchy sequence whose inverses escape
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
attribute [local instance] PiNat.metricSpaceNatNat forward

@[expose]
def cycle (n : ℕ) : P := (finRotate (n+1)).extendDomain Fin.equivSubtype

lemma cycle_inside (n i : ℕ) (hi : i < n) : cycle n i = i+1 := by
  have h := (finRotate (n+1)).extendDomain_apply_image Fin.equivSubtype (⟨i,by omega⟩ : Fin (n+1))
  change cycle n i = (finRotate (n+1) ⟨i,by omega⟩).val at h
  rw [h]; apply coe_finRotate_of_ne_last
  intro e; have eq := congrArg Fin.val e; simp at eq; omega

lemma cycle_end (n : ℕ) : cycle n n = 0 := by
  have h := (finRotate (n+1)).extendDomain_apply_image Fin.equivSubtype (Fin.last n)
  change cycle n n = (finRotate (n+1) (Fin.last n)).val at h; simpa using h

lemma cycle_outside (n i : ℕ) (hi : n < i) : cycle n i = i :=
  (finRotate (n+1)).extendDomain_apply_not_subtype Fin.equivSubtype (by omega)
lemma inv_zero (n : ℕ) : (cycle n).symm 0 = n := (cycle n).symm_apply_eq.mpr (cycle_end n).symm

lemma to_succ : Tendsto (fun n => feed (cycle n)) atTop (𝓝 Nat.succ) := by
  apply tendsto_pi_nhds.mpr; intro i; apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn; exact (cycle_inside n i hn).symm

/-- **Finite initial cycles converge forward to successor, while their inverse values escape.**
The cycle $(0,1,\ldots,n)$ fixes larger naturals. Its forward values converge coordinatewise
to successor and the cycles are Cauchy for the forward metric. The inverse takes zero to
$n$, so the sequence of inverses is not forward Cauchy.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem escaping_inverse : CauchySeq cycle ∧ (∀ n, (cycle n).symm 0 = n) ∧
    ¬ CauchySeq (fun n => (cycle n).symm) := by
  constructor
  · apply forward_isometry.isUniformInducing.cauchy_map_iff.mp
    rw [Filter.map_map]; apply Filter.Tendsto.cauchy_map (a := Nat.succ); exact to_succ
  · refine ⟨inv_zero,?_⟩; intro c
    have uc : UniformContinuous (fun p : P => p 0) :=
      (Pi.uniformContinuous_proj (fun _ : ℕ => ℕ) 0).comp forward_isometry.uniformContinuous
    have nc := uc.comp_cauchySeq c
    change CauchySeq (fun n => (cycle n).symm 0) at nc; simp_rw [inv_zero] at nc
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete nc
    have lim := hx (isOpen_discrete {x} |>.mem_nhds rfl)
    obtain ⟨N,hN⟩ := eventually_atTop.mp lim; have e := hN (N+x+1) (by omega)
    change N+x+1 = x at e; omega

end Topology.PermutationCompletion
