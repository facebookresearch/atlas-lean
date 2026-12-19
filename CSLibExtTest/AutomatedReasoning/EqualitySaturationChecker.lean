/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.EqualitySaturation.Checker

/-!
# Ground merge-log checker: executable boundary tests

Kernel-computed (`rfl`) acceptance and rejection cases for the first-slice replay kernel:
forward and backward input-equation rewrites at nested positions with semantic soundness,
earlier-merge reuse inside an application, and rejection of forward references,
self-references, invalid indices, invalid positions, wrong source subterms and wrong
claimed endpoints.
-/

namespace EqualitySaturationCheckerTests

open Cslib.AutomatedReasoning.EqualitySaturation MetaMathlibExt

/-- Constants `c0`, `c1`, `c2`, `c3` as ground terms. -/
private def c0 : GTerm := .const 0
private def c1 : GTerm := .const 1
private def c2 : GTerm := .const 2
private def c3 : GTerm := .const 3

/-- The single input equation `c0 = c1`. -/
private def R1 : List (GTerm × GTerm) := [(c0, c1)]

/-- Nested left term `app (app c0 c2) c3` and its `c0`-to-`c1` rewrite. -/
private def tNested : GTerm := .app (.app c0 c2) c3
private def uNested : GTerm := .app (.app c1 c2) c3

/-- A wrong endpoint that differs from `uNested` in the right subtree. -/
private def uWrong : GTerm := .app (.app c1 c2) c2

/-! ### Forward and reverse rewrites at nested positions -/

/-- Forward input-equation rewrite at the nested position `[false, false]` succeeds. -/
example : checkExplanation R1 [] [.ruleAt [false, false] 0 .Forward] tNested uNested = true :=
  rfl

/-- Reverse input-equation rewrite at the same nested position succeeds. -/
example : checkExplanation R1 [] [.ruleAt [false, false] 0 .Backward] uNested tNested = true :=
  rfl

/-- The constant interpretation satisfies the single input equation. -/
private theorem hsat1 (t s : GTerm) (h : (t, s) ∈ R1) :
    GTerm.eval (fun _ => (0 : ℕ)) (· + ·) t = GTerm.eval (fun _ => (0 : ℕ)) (· + ·) s := by
  simp only [R1, List.mem_singleton] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Semantic equality from the forward nested rewrite, via an empty log. -/
example : GTerm.eval (fun _ => (0 : ℕ)) (· + ·) tNested =
    GTerm.eval (fun _ => (0 : ℕ)) (· + ·) uNested :=
  egraph_explanation_semantic (mlog := []) (sts := [.ruleAt [false, false] 0 .Forward])
    hsat1 rfl rfl

/-- Closure membership from the reverse nested rewrite, via an empty log. -/
example : CongClosure (eqsOf R1) uNested tNested :=
  egraph_explanation_sound (mlog := []) (sts := [.ruleAt [false, false] 0 .Backward])
    rfl rfl

/-! ### Earlier-merge reuse -/

/-- First log entry: record `c0 = c1` by a root input-equation step. -/
private def m1 : MergeEntry := ((c0, c1), [.ruleAt [] 0 .Forward])

/-- The single-entry log checks. -/
example : checkMergeLog R1 [m1] = true :=
  rfl

/-- Reusing the earlier merge inside an application succeeds. -/
example : checkExplanation R1 (recordedMerges [m1])
    [.mergeAt [false] 0 .Forward] (.app c0 c2) (.app c1 c2) = true :=
  rfl

/-- The main theorem needs no separate validity assumption for the logged merge. -/
example : CongClosure (eqsOf R1) (.app c0 c2) (.app c1 c2) :=
  egraph_explanation_sound (mlog := [m1])
    (sts := [.mergeAt [false] 0 .Forward]) rfl rfl

/-- A second entry reusing the first entry also checks. -/
private def m2 : MergeEntry :=
  (((.app c0 c2), (.app c1 c2)), [.mergeAt [false] 0 .Forward])

example : checkMergeLog R1 [m1, m2] = true :=
  rfl

/-! ### Forward, self and invalid references -/

/-- A first entry citing merge index `1` is a forward reference and fails. -/
example : checkMergeLog R1 [((c0, c1), [.mergeAt [] 1 .Forward])] = false :=
  rfl

/-- A first entry citing merge index `0` is a self-reference and fails. -/
example : checkMergeLog R1 [((c0, c1), [.mergeAt [] 0 .Forward])] = false :=
  rfl

/-- A second entry citing index `1` cites itself and fails. -/
private def mSelf : MergeEntry :=
  (((.app c0 c2), (.app c1 c2)), [.mergeAt [false] 1 .Forward])

example : checkMergeLog R1 [m1, mSelf] = false :=
  rfl

/-- A final explanation citing an out-of-bounds merge index fails. -/
example : checkExplanation R1 (recordedMerges [m1])
    [.mergeAt [] 99 .Forward] c0 c1 = false :=
  rfl

/-- A final explanation citing an out-of-bounds input-equation index fails. -/
example : checkExplanation R1 [] [.ruleAt [] 5 .Forward] c0 c1 = false :=
  rfl

/-! ### Invalid positions, wrong sources and wrong endpoints -/

/-- Descending left through a constant fails. -/
example : checkExplanation R1 [] [.ruleAt [false] 0 .Forward] c0 c1 = false :=
  rfl

/-- A position that runs past a leaf fails. -/
example : checkExplanation R1 [] [.ruleAt [false, false] 0 .Forward]
    (.app c0 c2) (.app c1 c2) = false :=
  rfl

/-- A step whose source does not match the subterm fails. -/
example : checkExplanation R1 [] [.ruleAt [false] 0 .Forward]
    (.app c2 c3) (.app c1 c3) = false :=
  rfl

/-- A successful replay with a wrong claimed endpoint fails. -/
example : checkExplanation R1 [] [.ruleAt [false, false] 0 .Forward]
    tNested uWrong = false :=
  rfl

/-- The empty explanation proves reflexivity. -/
example : checkExplanation R1 [] [] c0 c0 = true :=
  rfl

/-- The empty log checks. -/
example : checkMergeLog R1 [] = true :=
  rfl

end EqualitySaturationCheckerTests
