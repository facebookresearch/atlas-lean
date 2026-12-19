/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Labels
import Mathlib.Tactic

/-!
# All cluster values of greatest common divisors
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ

@[expose]
def permitted (a b c : ℕ) : Prop :=
  if a = 0 then c ∣ b else if b = 0 then c ∣ a else c = a.gcd b

lemma exchange (a b c : ℕ) : Realized Nat.gcd a b c → Realized Nat.gcd b a c := by
  rintro ⟨s, t, hp, ls, lt, lv⟩
  exact ⟨t, s, fun k => (hp k).symm, lt, ls, by simpa [Nat.gcd_comm] using lv⟩

private lemma divisor_necessary {a b c : ℕ} (h : Realized Nat.gcd a b c) (pos : 0 < b) : c ∣ b := by
  obtain ⟨s, t, hp, _, lt, lv⟩ := h
  have et := (pos_limit pos).mp lt
  by_cases zero : c = 0
  · subst c; obtain ⟨k, hk, tk⟩ := (((zero_limit.mp lv) (b+1)).and et).exists
    rw [tk] at hk; have p := Nat.gcd_pos_of_pos_right (s k) pos
    have bound := Nat.le_of_dvd pos (Nat.gcd_dvd_right (s k) b); omega
  · obtain ⟨k, hk, tk⟩ := (((pos_limit (Nat.pos_of_ne_zero zero)).mp lv).and et).exists
    exact hk ▸ tk ▸ Nat.gcd_dvd_right (s k) (t k)

private lemma finite_necessary {a b c : ℕ} (h : Realized Nat.gcd a b c) (ha : 0 < a) (hb : 0 < b) :
    c = a.gcd b := by
  obtain ⟨s, t, _, ls, lt, lv⟩ := h
  have ev := ((pos_limit ha).mp ls).and ((pos_limit hb).mp lt)
  have lim : Tendsto (fun k => label ((s k).gcd (t k))) atTop (𝓝 (label (a.gcd b))) :=
    tendsto_const_nhds.congr' (ev.mono fun k h => by dsimp only; rw [h.1, h.2])
  exact label.injective (tendsto_nhds_unique lv lim)

private lemma all_at_tip (c : ℕ) : Realized Nat.gcd 0 0 c := by
  by_cases z : c = 0
  · subst c; refine ⟨fun k => k+1, fun k => k+1, fun k => ⟨Nat.succ_pos k, Nat.succ_pos k⟩,
      escape (fun k => by omega), escape (fun k => by omega), ?_⟩
    simpa using (escape (s := fun k => k+1) (fun k => by omega))
  · have pos : 0 < c := Nat.pos_of_ne_zero z
    refine ⟨fun k => (k+1)*c, fun k => (k+2)*c, fun _ => ⟨by positivity, by positivity⟩,
      escape (fun k => by nlinarith), escape (fun k => by nlinarith), ?_⟩
    have g (k : ℕ) : ((k+1)*c).gcd ((k+2)*c) = c := by
      rw [Nat.gcd_mul_right]; simp [show k+2=k+1+1 by omega]
    simpa only [g] using (tendsto_const_nhds (x := label c) (f := atTop (α := ℕ)))

private lemma at_one_tip {c b : ℕ} (pos : 0 < b) (dv : c ∣ b) : Realized Nat.gcd 0 b c := by
  have cp : 0 < c := Nat.pos_of_dvd_of_pos dv pos
  refine ⟨fun k => c + k*b, fun _ => b, fun _ => ⟨by positivity, pos⟩,
    escape (fun k => by nlinarith), tendsto_const_nhds, ?_⟩
  simpa only [Nat.gcd_add_mul_right_left, Nat.gcd_eq_left dv] using
    (tendsto_const_nhds (x := label c) (f := atTop (α := ℕ)))

/-- **The finite-pair gcd graph has precisely the divisor fibers at the boundary.**
In the convergent sequence of positive integers with one extra point, the closure of the gcd
graph has just the usual gcd over a pair of positive labels. Over one extra point and one
positive label $b$, in either order, its outputs are exactly the positive divisors of $b$.
Over two extra points every output occurs, including the extra point itself. Each listed
triple is a limit of a sequence whose two inputs are always positive.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, for context on the circle as a quotient group only.
The statement here is derived. -/
theorem gcd_fibers (a b c : ℕ) :
    (((label a, label b), label c) ∈ closure (finiteGraph Nat.gcd) ↔ permitted a b c) ∧
    (Realized Nat.gcd a b c ↔ permitted a b c) := by
  suffices e : Realized Nat.gcd a b c ↔ permitted a b c from ⟨(graph_iff ..).trans e, e⟩
  by_cases za : a = 0 <;> by_cases zb : b = 0
  · subst a; subst b; simp [permitted, all_at_tip]
  · subst a; simpa [permitted] using
      (show Realized Nat.gcd 0 b c ↔ c ∣ b from
        ⟨fun h => divisor_necessary h (Nat.pos_of_ne_zero zb),
        at_one_tip (Nat.pos_of_ne_zero zb)⟩)
  · subst b; simp only [permitted, za, ite_false, ite_true]; exact
      ⟨fun h => divisor_necessary (exchange _ _ _ h) (Nat.pos_of_ne_zero za),
        fun d => exchange _ _ _ (at_one_tip (Nat.pos_of_ne_zero za) d)⟩
  · have ha := Nat.pos_of_ne_zero za; have hb := Nat.pos_of_ne_zero zb
    simp only [permitted, za, zb, ite_false]; refine ⟨fun h => finite_necessary h ha hb, ?_⟩
    rintro rfl; exact ⟨fun _ => a, fun _ => b, fun _ => ⟨ha, hb⟩, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds⟩

end Topology.IntegerCircleChabauty
