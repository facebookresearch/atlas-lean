/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramUntil
import CSLibExt.Computability.CookLevin

/-!
# Search a framed list of bit words on the stack machine

Compare complete payloads, not decoded numbers. The procedure leaves the
needle unchanged and stops at the first match, rejecting an encountered
malformed frame. Its polynomial bound follows from consuming a frame at each
continuing step and from the checked cost of the comparison subprogram.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Test whether a stack is nonempty without changing it.**

Source: derived here. -/
def hasWord (a : K) : Program K Bool := StackProgram.Code.atom fun ret =>
  .peek a (fun _ p => p.isSome) (.goto fun b => ret (some b))

/-- **The presence test uses one TM2 step.**

Source: derived here. -/
theorem hasWord_run (a : K) (S : Store K) :
    Works (hasWord a) 1 S (some (!(S a).isEmpty, S)) := by
  intro L m pc ret hm v
  refine ⟨some (!(S a).isEmpty), S, !(S a).isEmpty, (Run.single ?_).le le_rfl, rfl⟩
  rw [show (hasWord a).start = () from rfl, hm ()]
  cases h : S a <;> simp [hasWord, StackProgram.Code.atom, TM2.stepAux, h]

private theorem frame_length_bound {raw p r : List Bool}
    (h : undelimit raw = some (p, r)) : p.length ≤ raw.length ∧ r.length < raw.length := by
  have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
  rw [he, List.length_append, length_delimit]
  omega

/-- **Specification of first-match search.** No suffix is read after a match. A malformed frame
encountered before a match causes failure.

Source: derived here. -/
def framedWordSearch (needle raw : List Bool) : Option (Bool × List Bool) :=
  if raw = [] then some (false, []) else
    match _h : undelimit raw with
    | none => none
    | some (p, r) => if p = needle then some (true, r) else framedWordSearch needle r
termination_by raw.length
decreasing_by exact (frame_length_bound _h).2

/-- **A search step consumes one frame or returns the answer at the end.** Stacks 0 and 1
hold the framed list and the needle; 2–5 are scratch.

Source: derived here. -/
noncomputable def findFrameStep (k : Fin 6 ↪ K) : Program K (Option Bool) :=
  bind (hasWord (k 0)) fun present =>
    if present then
      bind (splitFrame (k 0) (k 2) (k 3)) fun _ =>
        bind (equalWord (k 1) (k 2) (k 4) (k 5)) fun same =>
          bind (clear (k 2)) fun _ => pure (if same then some true else none)
    else pure (some false)

/-- **The actual search program.**

Source: derived here. -/
noncomputable def findFrameWord (k : Fin 6 ↪ K) : Program K Bool :=
  untilResult (findFrameStep k)

private theorem update_frame_clear (k : Fin 6 ↪ K) (S : Store K) (p r : List Bool)
    (he : S (k 2) = []) :
    update (setTwo S (k 0) (k 2) r p) (k 2) [] = update S (k 0) r := by
  funext j
  by_cases hj : j = k 2
  · subst j
    simp [setTwo, he, k.injective.ne (by decide : (2 : Fin 6) ≠ 0)]
  simp [setTwo, hj]

private theorem findFrameStep_run (k : Fin 6 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (findFrameStep k) (2 * (S (k 0)).length + 3 * (S (k 1)).length + 8) S
      (if S (k 0) = [] then some (some false, S) else
        (undelimit (S (k 0))).map fun (p, r) =>
          (if p = S (k 1) then some true else none, update S (k 0) r)) := by
  let a := k 0
  let b := k 1
  let dst := k 2
  let t := k 3
  let l := k 4
  let r := k 5
  let test := equalWord b dst l r
  let finish (same : Bool) : Program K (Option Bool) :=
    bind (clear dst) fun _ => pure (if same then some true else none)
  let read : Program K (Option Bool) := bind (splitFrame a dst t) fun _ => bind test finish
  let cont (present : Bool) := if present then read else pure (some false)
  change Works (bind (hasWord a) cont) (2 * (S a).length + 3 * (S b).length + 8) S
    (if S a = [] then some (some false, S) else
      (undelimit (S a)).map fun (p, r) =>
        (if p = S b then some true else none, update S a r))
  have hpeek := hasWord_run a S
  by_cases hempty : S a = []
  · have hpeek' : Works (hasWord a) 1 S (some (false, S)) := by
      simpa [hempty] using hpeek
    have h := bind_some (q := cont) hpeek' (pure_run (some false : Option Bool) S)
    have hbound : 1 + 1 ≤ 2 * (S a).length + 3 * (S b).length + 8 := by omega
    simpa only [hempty, ite_true] using h.mono hbound
  · have hpeek' : Works (hasWord a) 1 S (some (true, S)) := by
      cases hw : S a <;> simp_all
    have hs := splitFrame_run a dst t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S h3
    cases hw : undelimit (S a) with
    | none =>
      have hread : Works read ((S a).length + 2) S none :=
        bind_none (q := fun _ : Unit => bind test finish)
          (by simpa only [hw, Option.map_none] using hs)
      have h := bind_some (q := cont) hpeek' hread
      have hbound : 1 + ((S a).length + 2) ≤ 2 * (S a).length + 3 * (S b).length + 8 := by
        omega
      simpa only [ite_eq_right hempty, hw, Option.map_none] using h.mono hbound
    | some q =>
      obtain ⟨p, suffix⟩ := q
      let U := setTwo S a dst suffix p
      have hu {i : Fin 6} (h₀ : i ≠ 0) (h₂ : i ≠ 2) : U (k i) = S (k i) := by
        simp only [U, setTwo, a, dst, update_of_ne (k.injective.ne h₂),
          update_of_ne (k.injective.ne h₀)]
      have hub : U b = S b := hu (by decide) (by decide)
      have hud : U dst = p := by simp only [U, setTwo, update_self]
      have hul : U l = [] := (hu (by decide) (by decide)).trans h4
      have hur : U r = [] := (hu (by decide) (by decide)).trans h5
      have hsplit : Works (splitFrame a dst t) ((S a).length + 2) S (some ((), U)) := by
        simpa only [hw, Option.map_some, show S dst = [] from h2, List.append_nil] using hs
      have hd : Distinct4 b dst l r :=
        ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
          k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
      have he := equalWord_run b dst l r hd U hul hur
      rw [hub, hud] at he
      let same := decide (S b = p)
      have hf := clear_run dst U
      rw [hud, update_frame_clear k S p suffix h2] at hf
      have hfinish := bind_some (q := fun _ : Unit => pure (if same then some true else none)) hf
        (pure_run (if same then some true else none) (update S a suffix))
      have hread := bind_some (q := fun _ : Unit => bind test finish) hsplit
        (bind_some (q := finish) he hfinish)
      have h := bind_some (q := cont) hpeek' hread
      have hp := (frame_length_bound hw).1
      have hlen : 1 + ((S a).length + 2 + (3 * (S b).length + 3 + (p.length + 1 + 1))) ≤
          2 * (S a).length + 3 * (S b).length + 8 := by omega
      have hsame : (if same then some true else none) = (if p = S b then some true else none) := by
        by_cases heq : p = S b
        · simp [same, heq]
        · simp [same, heq, Ne.symm heq]
      rw [hsame] at h
      simpa only [ite_eq_right hempty, hw, Option.map_some] using h.mono hlen

private theorem findFrameWord_run_aux (k : Fin 6 ↪ K) (S : Store K) (L : ℕ)
    (hL : (S (k 0)).length ≤ L)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (findFrameWord k) (((S (k 0)).length + 1) * (2 * L + 3 * (S (k 1)).length + 8)) S
      ((framedWordSearch (S (k 1)) (S (k 0))).map fun (res, tail) =>
        (res, update S (k 0) tail)) := by
  let a := k 0
  let b := k 1
  let C := 2 * L + 3 * (S b).length + 8
  have hcost : 2 * (S a).length + 3 * (S b).length + 8 ≤ C := by
    dsimp only [C]
    change (S a).length ≤ L at hL
    omega
  have hslack : C ≤ ((S a).length + 1) * C := calc
    C = 1 * C := (Nat.one_mul C).symm
    _ ≤ ((S a).length + 1) * C := Nat.mul_le_mul_right C (by omega)
  have hstep := (findFrameStep_run k S h2 h3 h4 h5).mono hcost
  change Works (untilResult (findFrameStep k)) (((S a).length + 1) * C) S _
  rw [framedWordSearch]
  by_cases hx : S a = []
  · have H : Works (findFrameStep k) C S (some (some false, S)) :=
      by simpa only [a, hx, ite_true] using hstep
    have hu : update S a [] = S := by rw [← hx, update_eq_self]
    rw [ite_eq_left hx, Option.map_some]
    change Works (untilResult (findFrameStep k)) (((S a).length + 1) * C) S
      (some (false, update S a []))
    rw [hu]
    exact (untilResult_done H).mono hslack
  · rw [ite_eq_right hx]
    cases hw : undelimit (S a) with
    | none =>
      have H : Works (findFrameStep k) C S none :=
        by simpa only [a, ite_eq_right hx, hw, Option.map_none] using hstep
      exact (untilResult_fail H).mono hslack
    | some pr =>
      obtain ⟨p, tail⟩ := pr
      let U := update S a tail
      change Works (untilResult (findFrameStep k)) (((S a).length + 1) * C) S
        ((if p = S b then some (true, tail) else framedWordSearch (S b) tail).map
          fun (res, tail') => (res, update S a tail'))
      by_cases he : p = S b
      · have H : Works (findFrameStep k) C S (some (some true, U)) := by
          simpa only [a, b, ite_eq_right hx, hw, Option.map_some, ite_eq_left he] using hstep
        rw [ite_eq_left he]
        exact (untilResult_done H).mono hslack
      · have H : Works (findFrameStep k) C S (some (none, U)) := by
          simpa only [a, b, ite_eq_right hx, hw, Option.map_some, ite_eq_right he] using hstep
        have hu0 : U (k 0) = tail := update_self _ _ _
        have hu {i : Fin 6} (hi : i ≠ 0) : U (k i) = S (k i) :=
          update_of_ne (k.injective.ne hi) _ _
        have htail : (U (k 0)).length < (S (k 0)).length := hu0 ▸ (frame_length_bound hw).2
        have hr := findFrameWord_run_aux k U L (htail.le.trans hL)
          ((hu (by decide)).trans h2) ((hu (by decide)).trans h3)
          ((hu (by decide)).trans h4) ((hu (by decide)).trans h5)
        have hmem (tail' : List Bool) : update U (k 0) tail' = update S (k 0) tail' := by
          rw [show U = update S (k 0) tail from rfl, update_idem]
        rw [hu0, hu (by decide : (1 : Fin 6) ≠ 0)] at hr
        simp only [hmem] at hr
        rw [ite_eq_right he]
        have hbound : C + (tail.length + 1) * C ≤ ((S a).length + 1) * C := calc
          C + (tail.length + 1) * C = (1 + (tail.length + 1)) * C := by
            simpa only [Nat.one_mul] using (Nat.add_mul 1 (tail.length + 1) C).symm
          _ ≤ ((S a).length + 1) * C := Nat.mul_le_mul_right C (by
            change 1 + (tail.length + 1) ≤ (S (k 0)).length + 1
            rw [hu0] at htail
            omega)
        exact (untilResult_more H hr).mono hbound
termination_by (S (k 0)).length
decreasing_by exact htail

/-- **Actual search bound on every raw framed list.** The bound is quadratic in the list
and needle lengths, and the needle and all distinct scratch stacks are preserved on success.

Source: derived here. -/
theorem findFrameWord_run (k : Fin 6 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    Works (findFrameWord k)
      (((S (k 0)).length + 1) * (2 * (S (k 0)).length + 3 * (S (k 1)).length + 8)) S
      ((framedWordSearch (S (k 1)) (S (k 0))).map fun (res, tail) =>
        (res, update S (k 0) tail)) :=
  findFrameWord_run_aux k S _ le_rfl h2 h3 h4 h5

/-- **The first component of framed-list search is exact list membership.**

Source: derived here. -/
theorem framedWordSearch_encode (needle : List Bool) (ws : List (List Bool)) :
    (framedWordSearch needle (ws.map delimit).flatten).map Prod.fst =
      some (decide (needle ∈ ws)) := by
  induction ws with
  | nil => rw [framedWordSearch]; rfl
  | cons w ws ih =>
    change (framedWordSearch needle (delimit w ++ (ws.map delimit).flatten)).map Prod.fst = _
    have hn : delimit w ++ (ws.map delimit).flatten ≠ [] := by cases w <;> simp [delimit]
    rw [framedWordSearch, ite_eq_right hn, undelimit_delimit]
    by_cases h : w = needle
    · subst w
      simp
    · have h' : needle ≠ w := Ne.symm h
      simpa only [ite_eq_right h, List.mem_cons, h', false_or] using ih

end Cslib.Complexity.PolynomialEncoding.StackWords
