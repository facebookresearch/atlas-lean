/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Descent
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Realizing the retained splits with one real function
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S T : Set O}

private def weightTerm (h : T ⊆ S) (w : T → ℝ) (s : T) (p : R(S)) : ℝ :=
  if bit p (⟨s.val, h s.property⟩ : S) then w s else 0

private lemma term_cont (h : T ⊆ S) (w : T → ℝ) (s : T) : Continuous (weightTerm h w s) :=
  (show Continuous (fun b : Bool => if b then w s else 0) from continuous_of_discreteTopology).comp
    (bit_cont (⟨s.val, h s.property⟩ : S))

private lemma term_bound (h : T ⊆ S) (w : T → ℝ) (s : T) (p : R(S)) :
    ‖weightTerm h w s p‖ ≤ ‖w s‖ := by
  unfold weightTerm; split <;> simp

private lemma term_same (h : T ⊆ S) (w : T → ℝ) {s : T} {t : O} (ne : s.val ≠ t) :
    weightTerm h w s (mark S (level t) true) = weightTerm h w s (mark S (level t) false) := by
  let i : S := ⟨s.val, h s.property⟩
  have e := equal_off (p := mark S (level t) true) (q := mark S (level t) false) rfl i
    (fun e => ne (level_injective e).symm)
  exact congrArg (fun b : Bool => if b then w s else 0) e

/-- **Summable real weights prescribe the signed differences across split pairs.**
Give a subset $T$ of the split points real weights with summable absolute values. There is a
continuous real function whose upper value minus its lower value at each member of $T$ is
the prescribed weight, and whose two values coincide at every interior coordinate outside $T$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem weighted_jumps (h : T ⊆ S) (w : T → ℝ) (sum : Summable (fun t => ‖w t‖)) :
    ∃ f : C(R(S), ℝ), (∀ t : T, f (mark S (level t) true) - f (mark S (level t) false) = w t) ∧
      ∀ t ∉ T, f (mark S (level t) true) = f (mark S (level t) false) := by
  classical
  let f : C(R(S), ℝ) := ⟨fun p => ∑' t, weightTerm h w t p,
    continuous_tsum (term_cont h w) sum (term_bound h w)⟩
  have summ (p : R(S)) : Summable fun t => weightTerm h w t p :=
    sum.of_norm_bounded (fun t => term_bound h w t p)
  refine ⟨f, ?_, ?_⟩
  · intro t; change (∑' k, weightTerm h w k _) - (∑' k, weightTerm h w k _) = w t
    rw [← (summ _).tsum_sub (summ _), tsum_eq_single t]
    · have own (b : Bool) : bit (mark S (level t) b) (⟨t.val, h t.property⟩ : S) = b :=
        own_bit (⟨t.val, h t.property⟩ : S) b
      simp only [weightTerm, own, ite_true, Bool.false_eq_true, ite_false, sub_zero]
    · intro i ne; exact sub_eq_zero.mpr (term_same h w (fun eq => ne (Subtype.ext eq)))
  · intro t miss; exact tsum_congr fun i => term_same h w (fun eq => miss (eq ▸ i.property))

/-- **Exactly the countable subsets occur as the twin-jump set of one real function.**
A set of interior coordinates is the exact unequal-twin set of a continuous real function on
the $S$-split interval if and only if it is a countable subset of $S$. This includes the empty
set and does not require that the prescribed coordinates be isolated from one another.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem real_support_iff (S T : Set O) :
    (∃ f : C(R(S), ℝ), jumps f = T) ↔ T.Countable ∧ T ⊆ S := by
  classical
  constructor
  · rintro ⟨f, rfl⟩; exact countable_jumps f
  · rintro ⟨ct, h⟩; let := ct.toEncodable
    let w (t : T) : ℝ := (1/2 : ℝ) ^ Encodable.encode t
    have pos (t : T) : 0 < w t := pow_pos (by norm_num) _
    have sum : Summable (fun t => ‖w t‖) := by
      simpa only [Real.norm_eq_abs, abs_of_pos (pos _)] using
        (summable_geometric_two_encode (ι := T))
    obtain ⟨f, inside, outside⟩ := weighted_jumps h w sum
    refine ⟨f, Set.ext fun t => ⟨fun j => by_contra (fun miss => j (outside t miss).symm), ?_⟩⟩
    intro ht eq; have jump := inside ⟨t, ht⟩; rw [eq, sub_self] at jump
    exact (pos ⟨t, ht⟩).ne jump

end Topology.SplitInterval
