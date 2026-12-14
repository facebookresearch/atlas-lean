/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.NoCarry
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Rigidity of additive self-maps of the cut circle
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1
variable (f : UnitAddCircle →+ UnitAddCircle)

lemma half_options : value f (1 / 2) = 0 ∨ value f (1 / 2) = 1 / 2 := by
  let a := value f (1 / 2)
  have h : turn (a + a) = turn 0 := calc
    _ = f (turn (1 / 2)) + f (turn (1 / 2)) := congrArg₂ (·+·) (turn_value f _) (turn_value f _)
    _ = f (turn (1 / 2 + 1 / 2)) := (map_add ..).symm
    _ = 0 := by norm_num [turn, AddCircle.coe_period]
  obtain ⟨k, hk⟩ := turn_eq.mp h; have ha : a ∈ W := value_mem ..
  have k0 : 0 ≤ k := by exact_mod_cast (show 0 ≤ (k: ℝ) by linarith [ha.1])
  have k2 : k < 2 := by exact_mod_cast (show (k: ℝ) < 2 by linarith [ha.2])
  change a = 0 ∨ a = 1 / 2
  interval_cases k <;> norm_num at hk <;> first | left; linarith | right; linarith

private lemma mesh (h : Continuous[cut, cut] f) (m n : ℕ) (lt : m < n) :
    value f (m / n) = (2 * value f (1 / 2)) * (m / n) := by
  have dn : 0 < (n: ℝ) := by exact_mod_cast (show 0 < n by omega)
  let d : ℝ := 1 / (2 * n)
  have nd : (n: ℝ) * d = 1 / 2 := by dsimp [d]; field_simp
  have md : ((2 * m: ℕ):ℝ) * d = m / n := by dsimp [d]; push_cast; field_simp
  have lt' : (m: ℝ) / n < 1 := (div_lt_one dn).mpr (by exact_mod_cast lt)
  have hhalf := repeat_small f h n (x := d) (by dsimp [d]; positivity) (nd ▸ by norm_num)
  have hm := repeat_small f h (2 * m) (x := d) (by dsimp [d]; positivity) (md ▸ lt')
  rw [nd] at hhalf; rw [md] at hm; rw [hm, hhalf]; push_cast; field_simp

private lemma rational_read (h : Continuous[cut, cut] f) (q : ℚ) (hq : (q : ℝ) ∈ W) :
    value f q = (2 * value f (1 / 2)) * q := by
  obtain ⟨l, u⟩ := hq
  have pos : 0 < (q.den: ℝ) := by exact_mod_cast q.den_pos
  have lo : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast l)
  rw [Rat.cast_def] at u ⊢
  have up : q.num < (q.den: ℤ) := by exact_mod_cast (div_lt_one pos).mp u
  have eq := mesh f h q.num.toNat q.den (by omega)
  have cast : (q.num.toNat: ℝ) = (q.num: ℝ) := by exact_mod_cast Int.toNat_of_nonneg lo
  simpa only [cast] using eq

lemma linear_read (h : Continuous[cut, cut] f) {x : ℝ} (hx : x ∈ W) :
    value f x = (2 * value f (1 / 2)) * x := by
  obtain ⟨q, _, hq, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  have mem : ∀ᶠ n in atTop, (q n: ℝ) ∈ W := by
    filter_upwards [lim (Iio_mem_nhds hx.2)] with n hn; exact ⟨hx.1.trans (hq n).le, hn⟩
  have c : ContinuousOn (value f) W :=
    continuousOn_iff_continuous_domRestrict.mpr ((endo_test f).mp h)
  have lim' := (c x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, mem⟩)
  apply tendsto_nhds_unique lim'
  exact (tendsto_const_nhds.mul lim).congr' (mem.mono fun n hn => (rational_read f h (q n) hn).symm)

/-- **The only cut-continuous additive circle endomorphisms are zero and the identity.**
Read both input and output in the ordinary half-open interval $[0,1)$. An additive endomorphism
of the period-one circle is continuous in these coordinates exactly when it is zero or the
identity, as an equality of homomorphisms. The compact circle topology is not used on either
side of this continuity condition.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem rigidity : Continuous[cut, cut] f ↔ f = 0 ∨ f = AddMonoidHom.id _ := by
  constructor
  · intro h; rcases half_options f with k | k
    · left; ext z; have e := linear_read f h (coord_mem z)
      rw [k] at e; simp only [mul_zero, zero_mul] at e
      have v := turn_value f (coord z); rw [e, turn_coord] at v; exact v.symm
    · right; ext z; have e := linear_read f h (coord_mem z)
      rw [k] at e; norm_num at e; have v := turn_value f (coord z)
      rw [e, turn_coord] at v; exact v.symm
  · let := cut; rintro (rfl|rfl); exacts [continuous_const, continuous_id]

end Topology.CutCircle
