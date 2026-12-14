/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Operations
import Mathlib.Tactic

/-!
# Arithmetic of the positive lattice stratum
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

lemma meet_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    meet (lattice a, lattice b) = origin ↔ Irrational (a/b) := by
  constructor
  · intro e; rw [irrational_iff_ne_rational]; intro m n nz ratio
    have n' : (n : ℝ) ≠ 0 := by exact_mod_cast nz
    have eq := (div_eq_div_iff hb.ne' n').mp ratio
    have mem : (n : ℝ)*a ∈ carrier (meet (lattice a, lattice b)) :=
      ⟨(mem_lattice ..).mpr ⟨n, rfl⟩, (mem_lattice ..).mpr ⟨m, eq.symm.trans (mul_comm ..)⟩⟩
    rw [e] at mem; exact (mul_ne_zero n' ha.ne') mem
  · intro irr; apply ext'; apply le_antisymm _ bot_le
    intro x hx; obtain ⟨n, hn⟩ := (mem_lattice a x).mp hx.1
    obtain ⟨m, hm⟩ := (mem_lattice b x).mp hx.2
    by_cases z : n = 0
    · subst n; simpa using hn.symm
    · exfalso; apply irr.ne_rational m n; apply (div_eq_div_iff hb.ne' (by exact_mod_cast z)).mpr
      linarith

lemma join_ratio (a b : ℝ) : join (lattice a, lattice b) = line ↔ Irrational (a/b) := by
  have s : AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = AddSubgroup.closure {a, b} := by
    rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
      ← AddSubgroup.closure_union, Set.singleton_union]
  rw [← dense_addSubgroupClosure_pair_iff, ← s, dense_iff_closure_eq]
  exact ⟨fun e => congrArg (fun H : C => (carrier H : Set ℝ)) e,
    fun e => ext' (SetLike.coe_injective e)⟩

/-- **Incommensurable positive spacings give trivial intersection and full closed join.**
For two positive real numbers $a, b$, their integer-multiple subgroups have trivial
intersection if and only if $a/b$ is irrational. The closure of their sum is the whole real
line if and only if that ratio is irrational.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
This statement is derived here. -/
theorem lattice_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (meet (lattice a, lattice b) = origin ↔ Irrational (a/b)) ∧
    (join (lattice a, lattice b) = line ↔ Irrational (a/b)) := ⟨meet_ratio ha hb, join_ratio a b⟩

end Topology.RealChabauty
