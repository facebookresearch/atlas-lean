/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapley
public import Mathlib.Data.Fintype.EquivFin

/-! A proposal-count bound: until the last proposal there is an empty receiver;
no proposer can already have exhausted their complete list while that is true. -/
public section

namespace Cslib.Algorithms.Lean.Matching.GaleShapley
variable {n : ℕ} {mp wp : Fin n → Equiv.Perm (Fin n)}

private theorem exists_vacant_of_free {s : State n} (inv : Inv mp wp s) {m : Fin n} (free
    : Free s m) :
    ∃ w : Fin n, s.holder[w] = none := by
  by_contra! hall
  choose f hf using fun w => Option.ne_none_iff_exists'.mp (hall w)
  have hinj : Function.Injective f := by
    intro w v eq
    apply inv.inj w v (f w) (hf w)
    rw [eq,hf v]
  obtain ⟨w,hw⟩ := (Finite.injective_iff_surjective.mp hinj) m
  exact free w (hw ▸ hf w)

private theorem bound_before_proposal {s : State n} (inv : Inv mp wp s) {m : Fin n} (free
    : Free s m) :
    (∑ i : Fin n, s.next[i]) ≤ n * (n-1) := by
  obtain ⟨w,vac⟩ := exists_vacant_of_free inv free
  have all_lt (a : Fin n) : s.next[a] < n := by
    by_contra! h
    let j := (mp a).symm w
    have hj : j.val < s.next[a] := j.isLt.trans_le h
    obtain ⟨x,hx,_⟩ := inv.held a j hj
    have he : mp a j = w := (mp a).apply_symm_apply _
    have hh := congrArg (fun u : Fin n => s.holder[u]) he
    exact Option.some_ne_none x (hx.symm.trans (hh.trans vac))
  calc
    _ ≤ ∑ _i : Fin n, (n-1) := Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (all_lt i)
    _ = _ := by simp

/-- The actual sequential DA run makes at most `n * (n - 1) + 1` proposals for complete
strict lists of positive length. The last receiver to be visited was absent from everyone's
proposal history before the final accepted offer. This counts offers, not runtime. -/
theorem sum_next_le_last_receiver (n : ℕ) (mp wp : Fin n → Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (galeShapley mp wp).next[i]) ≤ n * (n-1) + 1 := by
  have all (fuel : ℕ) (s : State n) (inv : Inv mp wp s)
      (hs : (∑ i : Fin n, s.next[i]) ≤ n*(n-1)+1) :
      (∑ i : Fin n, (run mp wp fuel s).next[i]) ≤ n*(n-1)+1 := by
    induction fuel generalizing s with
    | zero => exact hs
    | succ fuel ih =>
      rw [run]
      split
      · exact hs
      · rename_i m h
        obtain ⟨fr,lt⟩ := chooser_some h
        apply ih _ (inv_propose inv fr lt)
        rw [sum_next_propose lt]
        exact Nat.add_le_add_right (bound_before_proposal inv fr) 1
  exact all _ _ inv_init (by simp [init])

end Cslib.Algorithms.Lean.Matching.GaleShapley
