/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.ShiftedFrameTracks
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! # A stage-controlled contraction of the stable real Stiefel space -/
noncomputable section
open Set Function Topology ContinuousMap unitInterval
open scoped lp

namespace StableStiefel
local notation "H" => ℓ²(ℕ, ℝ)

public def center (k : ℕ) : space k := stage k k (standardStage k)

public theorem center_coord (k : ℕ) (i : Fin k) (j : ℕ) : coords k
    (center k) i j = if i.val = j then 1 else 0 := by
  unfold center; rw [coords_stage, standardStage_apply, lp.single_apply, Pi.single_apply]
  simp [eq_comm]

private def atStage {k : ℕ} (side : Bool) (t : I) (z : space k) : space k :=
  let q := (covered z).choose
  let v := (covered z).choose_spec.choose
  stage k (q + k) (half side (t, v))

private lemma at_stage {k q : ℕ} (side : Bool) (t : I) (v : bounded k q) :
    atStage side t (stage k q v) = stage k (q + k) (half side (t, v)) := by
  let z := stage k q v; let n := (covered z).choose; let w := (covered z).choose_spec.choose
  have he : stage k n w = stage k q v := (covered z).choose_spec.choose_spec
  have eq := congrArg (coords k) he; simp only [coords_stage] at eq
  apply coords_injective; change coords k (stage k (n + k) _) = _
  simp only [coords_stage]; exact half_compatible side t w v eq

private def motion (k : ℕ) (side : Bool) : C(I × space k, space k) := by
  -- Descend the path-valued map on each stage before evaluating at the interval parameter.
  let track (z : space k) : C(I, space k) := ⟨fun t ↦ atStage side t z, by
    obtain ⟨q, v, rfl⟩ := covered z; simp only [at_stage]
    exact (stage k (q + k)).continuous.comp ((half side).continuous.comp
      (continuous_id.prodMk continuous_const))⟩
  have c : Continuous track := by
    apply (continuous_from _).mpr; intro q
    let a := (((stage k (q + k)).comp (half (q := q) side)).comp ContinuousMap.prodSwap).curry
    exact a.continuous.congr (fun v ↦ ContinuousMap.ext fun t ↦ (at_stage side t v).symm)
  exact (⟨track, c⟩ : C(space k, C(I, space k))).uncurry.comp ContinuousMap.prodSwap

private lemma motion_stage {k q : ℕ} (side : Bool) (t : I) (v : bounded k q) :
    motion k side (t, stage k q v) = stage k (q + k) (half side (t, v)) := at_stage ..

private lemma start {k : ℕ} (z : space k) : motion k false (0, z) = z := by
  obtain ⟨q, v, rfl⟩ := covered z; apply coords_injective
  rw [motion_stage, coords_stage, coords_stage, half_start]

private lemma meet {k : ℕ} (z : space k) : motion k true (0, z) = motion k false (1, z) := by
  obtain ⟨q, v, rfl⟩ := covered z; apply coords_injective
  simp only [motion_stage, coords_stage, (half_shift v).2]

private lemma finish {k : ℕ} (z : space k) : motion k true (1, z) = center k := by
  obtain ⟨q, v, rfl⟩ := covered z; apply coords_injective; funext i; apply lp.ext; funext j
  rw [motion_stage, coords_stage, half_end, center_coord]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

private def mid (k : ℕ) : C(space k, space k) :=
  (motion k false).comp ((ContinuousMap.const _ 1).prodMk (.id _))

private def left (k : ℕ) : (.id (space k) : C(_, _)).Homotopy (mid k) :=
  ⟨motion k false, start, fun _ ↦ rfl⟩

private def right (k : ℕ) : (mid k).Homotopy (.const _ (center k)) := ⟨motion k true, meet, finish⟩

/-- **A contraction of the real stable Stiefel space.**
The weak union of real Stiefel spaces of ordered $k$-frames has a continuous homotopy
from the identity to the constant map at the first $k$ standard coordinate vectors.
This includes the empty frame.

Source: Follows A. Hatcher, *Algebraic Topology*, author's online edition, §4.2,
Example 4.53, pp. 381–382, for the real stable Stiefel space
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def contraction (k : ℕ) : (.id (space k) : C(_, _)).Homotopy (.const _ (center k)) :=
  (left k).trans (right k)

public theorem contraction_stage {k q : ℕ} (v : bounded k q) (t : I) :
    contraction k (t, stage k q v) = if h : (t : ℝ) ≤ 1 / 2 then
      stage k (q + k) (half false (⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.2.1, h⟩⟩, v)) else
      stage k (q + k) (half true (⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 h).le, t.2.2⟩⟩, v)) := by
  unfold contraction; rw [Homotopy.trans_apply]; split_ifs <;> exact motion_stage _ _ v

/-- **Uniform stage control for the contraction of the stable Stiefel space.**
At every time, the contraction sends the entire $q$-coordinate stage of ordered real
$k$-frames into the $(q+k)$-coordinate stage.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem track_bound (k q : ℕ) (v : bounded k q) (t : I) : contraction k
    (t, stage k q v) ∈ range (stage k (q + k)) := by
  unfold contraction; rw [Homotopy.trans_apply]; split_ifs <;> exact ⟨_, (motion_stage _ _ v).symm⟩

/-- **The midpoint of the contraction shifts every frame vector by its rank.**
At time one half, the first $k$ entries of every frame vector are zero and each of its
original entries occurs $k$ positions later.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem midpoint (k : ℕ) (z : space k) (i : Fin k) (j : ℕ) :
    coords k (contraction k (⟨1 / 2, by constructor <;> norm_num⟩,
      z)) i j = if j < k then 0 else coords k z i (j - k) := by
  obtain ⟨q, v, rfl⟩ := covered z
  have eq : contraction k (⟨1 / 2, by constructor <;> norm_num⟩, stage k q v) = motion k false
    (1, stage k q v) := by
    unfold contraction; rw [Homotopy.trans_apply, dite_eq_left (by norm_num)]
    apply congrArg (fun t ↦ motion k false (t, stage k q v)); apply Subtype.ext; norm_num
  rw [eq, motion_stage, coords_stage, (half_shift v).1, shift_coord, coords_stage]

public theorem contractible (k : ℕ) : ContractibleSpace (space k) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨center k, ⟨contraction k⟩⟩

end StableStiefel
end
