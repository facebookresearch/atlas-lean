/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Identifying rotating proposal rights from one discounted share -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ProposerCalendarAliases
open Finset

/-- **Value of a finite block of proposal rights.** A true entry gives the first
party the next proposal and a false entry the second. Discount successive rounds by
the same real factor $d$ with $0<d<1$. Starting at the beginning of a block, value a
proposal right now at one; the empty block has value zero. If a nonempty block of
length $m$ repeats, multiply the block's value by $(1-d)/(1-d^m)$ to obtain its
normalized discounted share. Comparisons between equal-length blocks use the numerator.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, describes the
bargaining setting. The proposal calendar and its discounted value are specified here. -/
def credit (d : ℝ) : List Bool → ℝ
  | [] => 0
  | b::bs => (if b then 1 else 0) + d * credit d bs

/-- **One half is the sharp uniform threshold for reading a proposer calendar.**
At every positive discount at most one half, two finite blocks of the same length
with the same value have the same entries. For any positive tolerance there is a
discount strictly between one half and one, less than that tolerance above one half,
where different equal-length blocks have the same value. One begins with a proposal
and then only waits; its rival waits once and then proposes every round. Substituting
one block for the other between any common finite prefix and suffix still preserves
value. Thus repeated independent substitutions can conceal many different calendars.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, concerns a
bargaining problem. The threshold and the interchangeable proposal blocks are proved here. -/
theorem identify :
    (∀ d ∈ Set.Ioc (0 : ℝ) (1 / 2),∀ x y : List Bool,
      x.length=y.length → credit d x=credit d y → x=y) ∧
      ∀ ε>0,∃ d ∈ Set.Ioo (1 / 2 : ℝ) (min 1 (1 / 2 + ε)),∃ m : ℕ,
        let x := true::List.replicate m false; let y := false::List.replicate m true
        x≠y ∧ ∀ u v : List Bool, credit d (u++x++v)=credit d (u++y++v) := by
  have sep d (hd : d ∈ Set.Ioc (0 : ℝ) (1 / 2)) (x : List Bool) : 0≤credit d x ∧ credit d x<2 := by
    induction x with
    | nil => norm_num [credit]
    | cons a xs ih =>
      have lo := mul_nonneg hd.1.le ih.1; have hi := mul_lt_mul_of_pos_left ih.2 hd.1
      cases a <;> simp only [credit, Bool.false_eq_true,↓reduceIte, zero_add] <;>
        constructor <;> linarith only [lo, hi, hd.2]
  constructor
  · intro d hd x; induction x with
    | nil => intro y len _; simpa using len.symm
    | cons a xs ih =>
      intro y len eq; cases y with
      | nil => simp at len
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        have z := sep d hd xs; have w := sep d hd ys
        have lo := mul_nonneg hd.1.le z.1; have low := mul_nonneg hd.1.le w.1
        have hi := mul_lt_mul_of_pos_left z.2 hd.1; have high := mul_lt_mul_of_pos_left w.2 hd.1
        cases a <;> cases b <;> simp only [credit, Bool.false_eq_true,↓reduceIte, zero_add] at eq
        all_goals first | exfalso; linarith only [lo, low, hi, high, hd.2, eq] |
          congr 1; apply ih ys len; exact mul_left_cancel₀ hd.1.ne' (by linarith only [eq])
  · intro ε ep; let b := 1 / 2 + min (ε / 2) (1 / 4)
    have l : 1 / 2<b := by
      dsimp [b]; have g : (0 : ℝ)<min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      linarith
    have h : b<1 := by dsimp [b]; linarith only [min_le_right (ε / 2) (1 / 4 : ℝ)]
    have be : b<1 / 2 + ε := by dsimp [b]; linarith only [min_le_left (ε / 2) (1 / 4 : ℝ), ep]
    have bp : 0<b := by linarith
    obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one (div_pos (show 0<2 * b - 1 by linarith) bp) h
    let f := fun d : ℝ => d*∑ i ∈ range m, d ^ i
    have left : f (1 / 2)<1 := by
      have z := geom_sum_mul_neg (1 / 2 : ℝ) m; dsimp [f]
      linarith only [z, pow_pos (by norm_num : (0 : ℝ)<1 / 2) m]
    have right : 1<f b := by
      have z := geom_sum_mul_neg b m; have s := (lt_div_iff₀ bp).1 small
      by_contra! no; have w := mul_nonneg (sub_nonneg.mpr no) (sub_nonneg.mpr h.le)
      dsimp [f] at w; nlinarith only [w, s, congrArg (fun x => b * x) z]
    have cont : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨d, db, root⟩ := intermediate_value_Icc l.le cont.continuousOn
      (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨left.le, right.le⟩)
    have low : 1 / 2<d := lt_of_le_of_ne db.1 (by rintro rfl; linarith only [root, left])
    refine ⟨d,⟨low, lt_min (db.2.trans_lt h) (db.2.trans_lt be)⟩, m, ?_, ?_⟩
    · simp
    · have rep (a : Bool) n : credit d (List.replicate n a)=
          (if a then 1 else 0)*∑ i ∈ range n, d ^ i := by
        induction n with
        | zero => simp [credit]
        | succ n ih =>
          rw [List.replicate_succ, credit, ih, sum_range_succ']
          cases a <;> simp [pow_succ, mul_sum, mul_comm, add_comm]
      have app (u v : List Bool) : credit d (u++v)=credit d u + d ^ u.length * credit d v := by
        induction u with
        | nil => simp [credit]
        | cons a us ih => simp only [List.cons_append, credit, ih, List.length_cons, pow_succ]; ring
      intro u v
      simp only [app, List.length_append, List.length_cons, List.length_replicate, credit, rep]
      dsimp [f] at root
      simp only [Bool.false_eq_true,↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, one_mul]
      rw [root]

end MathlibExt.GameTheory.ProposerCalendarAliases
