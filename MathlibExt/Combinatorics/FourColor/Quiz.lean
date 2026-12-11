/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/quiz.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Part

/-!
# Quizzes: embedding tests for configurations

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`quiz.v`).

A quiz is a pair of binary trees, *questions*, that cover the inner regions of a configuration
and store their arities. Walking a question from a dart of a cubic map visits darts with
`qstepL` and `qstepR` moves, and the question *fits* when the visited arities match the stored
ones.

## Main definitions

* `Qarity`: the arities `5, …, 11` that occur in configurations.
* `Question`, `Quiz`: question trees and quizzes.
* `Hypermap.qstepL`, `Hypermap.qstepR`: the left and right moves at a cubic node.
* `Hypermap.walkq`, `Hypermap.Fitq`, `Hypermap.walkqz`, `Hypermap.Fitqz`: the darts visited by a
  question or quiz and the fitting predicates.
* `Hypermap.ValidQuiz`, `Hypermap.embedqz`: valid quizzes and the induced map from a
  configuration into a map that the quiz fits.

## Main statements

* `Hypermap.quiz_preembedding`: a quiz valid for a configuration that fits a plain cubic map
  gives a preembedding of the configuration's kernel.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Configuration arities** (Gonthier's `qarity`): the face arities `5, …, 11` that occur in
configurations (`9`, `10` and `11` only at the hub). -/
inductive Qarity
  /-- Arity `5`. -/
  | qa5
  /-- Arity `6`. -/
  | qa6
  /-- Arity `7`. -/
  | qa7
  /-- Arity `8`. -/
  | qa8
  /-- Arity `9`. -/
  | qa9
  /-- Arity `10`. -/
  | qa10
  /-- Arity `11`. -/
  | qa11
  deriving DecidableEq, Repr, Inhabited

/-- The arity denoted by a `Qarity`: `qaN` denotes `N`. -/
def Qarity.toNat : Qarity → ℕ
  | qa5 => 5 | qa6 => 6 | qa7 => 7 | qa8 => 8 | qa9 => 9 | qa10 => 10 | qa11 => 11

/-- `qarityOfNat n` (Gonthier's `qarity_of_nat`) is `qaN` for `n = N ∈ {5, …, 10}`, and `qa11`
otherwise. -/
def qarityOfNat : ℕ → Qarity
  | 5 => .qa5 | 6 => .qa6 | 7 => .qa7 | 8 => .qa8 | 9 => .qa9 | 10 => .qa10 | _ => .qa11

lemma qarityOfNat_toNat (qa : Qarity) : qarityOfNat qa.toNat = qa := by
  cases qa <;> rfl

/-- **Questions** (Gonthier's `question`): embedding test trees. `ask0` checks nothing, `ask1 qa`
checks the arity `qa`; `askL qa q` and `askR qa q` check `qa` then move by `qstepL` or `qstepR`
and check `q`; `askLR qa ql qr` checks `qa` then both branches; `askLL qa q` and `askRR qa q`
first move by `qstepL` or `qstepR`, then behave like `askL qa q` or `askR qa q`. -/
inductive Question
  /-- No check. -/
  | ask0
  /-- Check the arity `qa`. -/
  | ask1 (qa : Qarity)
  /-- Check `qa`, then `ql` after a left step. -/
  | askL (qa : Qarity) (ql : Question)
  /-- Check `qa`, then `qr` after a right step. -/
  | askR (qa : Qarity) (qr : Question)
  /-- Check `qa`, then `ql` after a left step and `qr` after a right step. -/
  | askLR (qa : Qarity) (ql qr : Question)
  /-- Left step, then check `qa` and `ql` after another left step. -/
  | askLL (qa : Qarity) (ql : Question)
  /-- Right step, then check `qa` and `qr` after another right step. -/
  | askRR (qa : Qarity) (qr : Question)
  deriving DecidableEq, Repr, Inhabited

/-- `isQaskR q` holds when `q` is an `askR` node. -/
def isQaskR : Question → Bool
  | .askR _ _ => true
  | _ => false

/-- **Question arities** (Gonthier's `flatq`): the arities stored in `q`, in prefix order. -/
def flatq : Question → List ℕ
  | .ask0 => []
  | .ask1 qa => [qa.toNat]
  | .askL qa ql => qa.toNat :: flatq ql
  | .askR qa qr => qa.toNat :: flatq qr
  | .askLR qa ql qr => qa.toNat :: (flatq ql ++ flatq qr)
  | .askLL qa qll => qa.toNat :: flatq qll
  | .askRR qa qrr => qa.toNat :: flatq qrr

/-- **Mirror questions** (Gonthier's `flipq`): exchange left and right throughout. -/
def flipq : Question → Question
  | .askL qa ql => .askR qa (flipq ql)
  | .askR qa qr => .askL qa (flipq qr)
  | .askLR qa ql qr => .askLR qa (flipq qr) (flipq ql)
  | .askLL qa qll => .askRR qa (flipq qll)
  | .askRR qa qrr => .askLL qa (flipq qrr)
  | q => q

/-- **Quizzes** (Gonthier's `quiz`): a pair of questions testing for a configuration from the
initial edge of its construction program. -/
inductive Quiz
  /-- The quiz with questions `q0` and `q1`. -/
  | mk (q0 q1 : Question)
  deriving DecidableEq, Repr, Inhabited

/-- `isQuizR qz` holds when both questions of `qz` are `askR` nodes. -/
def isQuizR : Quiz → Bool
  | .mk q0 q1 => isQaskR q0 && isQaskR q1

/-- The arities stored in a quiz: `flatq q0 ++ flatq q1`. -/
def flatqz : Quiz → List ℕ
  | .mk q0 q1 => flatq q0 ++ flatq q1

/-- **Mirror quizzes** (Gonthier's `flipqz`): for `mk (askR qa0 q01) (askR qa1 q10)`, the quiz
`mk (askR qa0 (flipq q10)) (askR qa1 (flipq q01))`; other quizzes are unchanged. -/
def flipqz : Quiz → Quiz
  | .mk (.askR qa0 q01) (.askR qa1 q10) => .mk (.askR qa0 (flipq q10)) (.askR qa1 (flipq q01))
  | qz => qz

namespace Hypermap

variable (G : Hypermap)

/-- **Left step** (Gonthier's `qstepL`): `node (edge (node x))`. -/
def qstepL (x : G.Dart) : G.Dart := G.node (G.edge (G.node x))

/-- **Right step** (Gonthier's `qstepR`): `node (edge x)`. -/
def qstepR (x : G.Dart) : G.Dart := G.node (G.edge x)

/-- **Question walk** (Gonthier's `walkq`): the darts visited when testing `q` at `x`, in prefix
order; `askLL` visits `edge (node (qstepL x))`, and `askRR` visits `qstepR x`, first. -/
def walkq : G.Dart → Question → List G.Dart
  | _, .ask0 => []
  | x, .ask1 _ => [x]
  | x, .askL _ ql => x :: walkq (G.qstepL x) ql
  | x, .askR _ qr => x :: walkq (G.qstepR x) qr
  | x, .askLR _ ql qr => x :: (walkq (G.qstepL x) ql ++ walkq (G.qstepR x) qr)
  | x, .askLL _ qll => G.edge (G.node (G.qstepL x)) :: walkq (G.qstepL (G.qstepL x)) qll
  | x, .askRR _ qrr => G.qstepR x :: walkq (G.qstepR (G.qstepR x)) qrr

/-- **Fitting a question** (Gonthier's `fitq`): the arities of `walkq x q` are `flatq q`. -/
def Fitq (x : G.Dart) (q : Question) : Prop := flatq q = (G.walkq x q).map G.arity

/-- **Quiz walk** (Gonthier's `walkqz`): `walkq x q0 ++ walkq (edge x) q1`. -/
def walkqz (x : G.Dart) : Quiz → List G.Dart
  | .mk q0 q1 => G.walkq x q0 ++ G.walkq (G.edge x) q1

/-- **Fitting a quiz** (Gonthier's `fitqz`): the arities of `walkqz x qz` are `flatqz qz`. -/
def Fitqz (x : G.Dart) (qz : Quiz) : Prop := flatqz qz = (G.walkqz x qz).map G.arity

lemma length_walkq (x : G.Dart) (q : Question) : (G.walkq x q).length = (flatq q).length := by
  induction q generalizing x <;> simp_all [walkq, flatq]

/-! ### Quiz embeddings -/

open Classical in
/-- **Face index** (Gonthier's `findex face y x`): the least `n` with `face^n y = x`, and `0`
when `x` is not in the face of `y`. -/
noncomputable def faceIndex (y x : G.Dart) : ℕ :=
  if h : ∃ n, G.face^[n] y = x then Nat.find h else 0

lemma faceIndex_iterate (y : G.Dart) (n : ℕ) :
    G.faceIndex y (G.face^[n] y) = n % G.arity y := by
  have hex : ∃ m, G.face^[m] y = G.face^[n] y := ⟨n, rfl⟩
  have hmod : G.face^[n % G.arity y] y = G.face^[n] y := (G.iterate_face_mod y n).symm
  have hle : Nat.find hex ≤ n % G.arity y := Nat.find_min' hex hmod
  have hlt : n % G.arity y < G.arity y := Nat.mod_lt _ (G.arity_pos y)
  unfold faceIndex
  simp only [hex, ↓reduceDIte]
  exact Function.iterate_injOn_Iio_minimalPeriod (show Nat.find hex < G.arity y by omega) hlt
    ((Nat.find_spec hex).trans hmod.symm)

/-- Iterating `face` on a dart `z` of the same arity as `y`, `faceIndex y (face^n y)` times, is
iterating it `n` times. -/
lemma iterate_faceIndex_iterate {G' : Hypermap} {y : G.Dart} {z : G'.Dart}
    (hz : G'.arity z = G.arity y) (n : ℕ) :
    G'.face^[G.faceIndex y (G.face^[n] y)] z = G'.face^[n] z := by
  rw [faceIndex_iterate, ← hz, ← G'.iterate_face_mod]

/-- Transport along a face: for `z` of the same arity as `y` and `x` in the face of `y`,
`face^(faceIndex y (face^n x)) z = face^n (face^(faceIndex y x) z)`, and the latter dart has the
arity of `x`. -/
private lemma iterate_faceIndex_face_iterate {G' : Hypermap} {y x : G.Dart} {z : G'.Dart}
    (har : G'.arity z = G.arity y) (hyx : G.cface y x) (n : ℕ) :
    G'.face^[G.faceIndex y (G.face^[n] x)] z = G'.face^[n] (G'.face^[G.faceIndex y x] z) ∧
      G'.arity (G'.face^[G.faceIndex y x] z) = G.arity x := by
  obtain ⟨k, rfl⟩ := cface_iff_exists_iterate.1 hyx
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_add_apply, iterate_faceIndex_iterate _ har,
      iterate_faceIndex_iterate _ har, ← Function.iterate_add_apply]
  · rw [iterate_faceIndex_iterate _ har, G'.arity_face_iterate, har, G.arity_face_iterate]

lemma length_walkqz (x : G.Dart) (qz : Quiz) : (G.walkqz x qz).length = (flatqz qz).length := by
  cases qz
  simp [walkqz, flatqz, length_walkq]

open Classical in
/-- **Quiz embedding** (Gonthier's `embedqz`): with `s0c = walkqz x0c qz`, `s0m = walkqz x0m qz`
and `i` the first index with `cface x s0c[i]`, `embedqz x0m x0c qz x = face^j s0m[i]`, where
`j = faceIndex s0c[i] x` (with the defaults `x0c`, `x0m` past the ends of the walks). -/
noncomputable def embedqz {Gm Gc : Hypermap} (x0m : Gm.Dart) (x0c : Gc.Dart) (qz : Quiz)
    (x : Gc.Dart) : Gm.Dart :=
  Gm.face^[Gc.faceIndex ((Gc.walkqz x0c qz).getD
      ((Gc.walkqz x0c qz).findIdx fun y => decide (Gc.cface x y)) x0c) x]
    ((Gm.walkqz x0m qz).getD ((Gc.walkqz x0c qz).findIdx fun y => decide (Gc.cface x y)) x0m)

/-- **Valid quizzes** (Gonthier's `valid_quiz`): `isQuizR qz ∧ Fitqz x0 qz ∧
Simple (walkqz x0 qz) ∧ ∀ x, fband (walkqz x0 qz) x ↔ kernel r x`, i.e. `qz` is a pair of `askR`
questions that fits at `x0`, whose walk is face-simple and has the kernel of `r` as face band. -/
structure ValidQuiz {G : Hypermap} (r : List G.Dart) (x0 : G.Dart) (qz : Quiz) : Prop where
  /-- Both questions are `askR` nodes. -/
  quizR : isQuizR qz = true
  /-- The quiz fits at `x0`. -/
  fit : G.Fitqz x0 qz
  /-- The walk of the quiz is face-simple. -/
  simple : G.Simple (G.walkqz x0 qz)
  /-- The face band of the walk is the kernel of `r`. -/
  fband_iff : ∀ x, G.fband (G.walkqz x0 qz) x ↔ G.kernel r x

section QuizEmbedding

private lemma getD_eq_getElem' {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, hn]

variable {Gm Gc : Hypermap} {rc : List Gc.Dart} {x0m : Gm.Dart} {x0c : Gc.Dart} {qz : Quiz}

private lemma arity_walkqz_getElem (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) {i : ℕ}
    (hi : i < (Gc.walkqz x0c qz).length) (hi' : i < (Gm.walkqz x0m qz).length) :
    Gm.arity (Gm.walkqz x0m qz)[i] = Gc.arity (Gc.walkqz x0c qz)[i] := by
  have h := congrArg (fun l : List ℕ => l[i]?) (hfit.symm.trans hqz.fit)
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using h

private lemma length_walkqz_eq :
    (Gc.walkqz x0c qz).length = (Gm.walkqz x0m qz).length := by
  rw [length_walkqz, length_walkqz]

open Classical in
/-- `embedqz` maps the walk of a valid quiz onto the walk in `Gm`: `h s0c[i] = s0m[i]`. -/
private lemma embedqz_walkqz_getElem (hqz : ValidQuiz rc x0c qz) {i : ℕ}
    (hi : i < (Gc.walkqz x0c qz).length) (hi' : i < (Gm.walkqz x0m qz).length) :
    embedqz x0m x0c qz (Gc.walkqz x0c qz)[i] = (Gm.walkqz x0m qz)[i] := by
  have hidx : ((Gc.walkqz x0c qz).findIdx fun y =>
      decide (Gc.cface (Gc.walkqz x0c qz)[i] y)) = i := by
    refine (List.findIdx_eq hi).2 ⟨by simpa using Gc.cface_refl _, fun j hj => ?_⟩
    have := List.pairwise_iff_getElem.1 hqz.simple j i (by omega) hi hj
    simpa using fun h => this (cface_symm h)
  unfold embedqz
  rw [hidx, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hi']
  have h0 := Gc.faceIndex_iterate (Gc.walkqz x0c qz)[i] 0
  rw [Function.iterate_zero_apply, Nat.zero_mod] at h0
  rw [h0, Function.iterate_zero_apply]

open Classical in
/-- On the kernel, `embedqz` commutes with the iterates of `face`. -/
private lemma embedqz_face_iterate (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz)
    {x : Gc.Dart} (hx : Gc.kernel rc x) (n : ℕ) :
    embedqz x0m x0c qz (Gc.face^[n] x) = Gm.face^[n] (embedqz x0m x0c qz x) ∧
      Gm.arity (embedqz x0m x0c qz x) = Gc.arity x := by
  have hp : (fun y => decide (Gc.cface (Gc.face^[n] x) y)) = fun y => decide (Gc.cface x y) :=
    funext fun y => decide_eq_decide.2
      ⟨fun h => cface_trans (Gc.cface_face_iterate x n) h,
        fun h => cface_trans (cface_symm (Gc.cface_face_iterate x n)) h⟩
  obtain ⟨w, hw, hxw⟩ := (hqz.fband_iff x).2 hx
  have hi : ((Gc.walkqz x0c qz).findIdx fun y => decide (Gc.cface x y)) <
      (Gc.walkqz x0c qz).length := List.findIdx_lt_length_of_exists ⟨w, hw, by simpa using hxw⟩
  have hi' := hi
  rw [length_walkqz_eq (x0m := x0m)] at hi'
  have hy := List.findIdx_getElem (w := hi)
  simp only [decide_eq_true_eq] at hy
  have har := arity_walkqz_getElem hqz hfit hi hi'
  unfold embedqz
  rw [hp, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hi']
  exact iterate_faceIndex_face_iterate _ har (cface_symm hy) n

/-- **Face commutation** (Gonthier's `embedqz_face`): if `qz` is valid for `rc` at `x0c`
(`ValidQuiz`) and fits `Gm` at `x0m` (`Fitqz`), then on the kernel of `rc`, `embedqz` commutes
with `face`. -/
theorem embedqz_face (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) (x : Gc.Dart)
    (hx : Gc.kernel rc x) : embedqz x0m x0c qz (Gc.face x) = Gm.face (embedqz x0m x0c qz x) :=
  (embedqz_face_iterate hqz hfit hx 1).1

/-- **Arity preservation** (Gonthier's `embedqz_arity`): if `qz` is valid for `rc` at `x0c`
(`ValidQuiz`) and fits `Gm` at `x0m` (`Fitqz`), then on the kernel of `rc`, `embedqz` preserves
arities. -/
theorem embedqz_arity (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) (x : Gc.Dart)
    (hx : Gc.kernel rc x) : Gm.arity (embedqz x0m x0c qz x) = Gc.arity x :=
  (embedqz_face_iterate hqz hfit hx 0).2

/-! The walk lemmas hold for any `h` commuting with `face` on the kernel. -/

section Walks

variable {h : Gc.Dart → Gm.Dart}

private lemma kernel_edge_node {x : Gc.Dart} : Gc.kernel rc (Gc.edge (Gc.node x)) ↔
    Gc.kernel rc x := by
  rw [← kernel_face, face_edge_node]

private lemma node_node_of_kernel (hGc : Gc.PlainQuasicubic rc) {x : Gc.Dart}
    (hx : Gc.kernel rc x) : Gc.node (Gc.node x) = Gc.face (Gc.edge x) := by
  apply Gc.node_injective
  rw [(hGc.quasicubic x (not_mem_of_kernel hx)).1, Gc.node_face_edge]

private lemma node_node_node_of_kernel (hGc : Gc.PlainQuasicubic rc) {x : Gc.Dart}
    (hx : Gc.kernel rc x) : Gc.node (Gc.node (Gc.node x)) = x :=
  (hGc.quasicubic x (not_mem_of_kernel hx)).1

/-- In a plain map, `node (qstepL (node y)) = face (face (edge y))` when `node² y = face (edge y)`
and `node³` fixes `face (face (edge y))`. -/
private lemma node_qstepL_node {G : Hypermap} (hp : G.Plain) {y : G.Dart}
    (h2 : G.node (G.node y) = G.face (G.edge y))
    (h3 : G.node (G.node (G.node (G.face (G.face (G.edge y))))) = G.face (G.face (G.edge y))) :
    G.node (G.qstepL (G.node y)) = G.face (G.face (G.edge y)) := by
  unfold qstepL
  rw [h2, ← hp.node_face (G.face (G.edge y)), h3]

private lemma node_qstepL_node_m (hGm : Gm.PlainCubic) (y : Gm.Dart) :
    Gm.node (Gm.qstepL (Gm.node y)) = Gm.face (Gm.face (Gm.edge y)) :=
  node_qstepL_node hGm.plain (hGm.cubic.node_node y) (hGm.cubic.node_node_node _)

private lemma node_qstepL_node_c (hGc : Gc.PlainQuasicubic rc) {x : Gc.Dart}
    (hx : Gc.kernel rc x) (hex : Gc.kernel rc (Gc.edge x)) :
    Gc.node (Gc.qstepL (Gc.node x)) = Gc.face (Gc.face (Gc.edge x)) := by
  refine node_qstepL_node hGc.plain (node_node_of_kernel hGc hx)
    (node_node_node_of_kernel hGc ?_)
  rw [kernel_face, kernel_face]
  exact hex

variable (hGm : Gm.PlainCubic) (hGc : Gc.PlainQuasicubic rc)
  (hface : ∀ x, Gc.kernel rc x → h (Gc.face x) = Gm.face (h x))
include hface

private lemma h_eq_of_kernel {w : Gc.Dart} (hw : Gc.kernel rc w) :
    h w = Gm.edge (Gm.node (h (Gc.face w))) := by
  rw [hface w hw, Gm.edge_node_face]

omit hface in
include hGm hGc in
private lemma edge_mem_edgeCentral {x : Gc.Dart} (hx : x ∈ edgeCentral h) :
    Gc.edge x ∈ edgeCentral h := by
  change h (Gc.edge (Gc.edge x)) = Gm.edge (h (Gc.edge x))
  have hx' : h (Gc.edge x) = Gm.edge (h x) := hx
  rw [hGc.plain.edge_edge, hx', hGm.plain.edge_edge]

private lemma node_mem_edgeCentral {x : Gc.Dart} (hx : Gc.kernel rc x)
    (hnx : h (Gc.node x) = Gm.node (h x)) : Gc.node x ∈ edgeCentral h := by
  change h (Gc.edge (Gc.node x)) = Gm.edge (h (Gc.node x))
  rw [h_eq_of_kernel hface (kernel_edge_node.2 hx), face_edge_node, hnx]

include hGm hGc in
/-- The darts of a question walk from `node x` are edge-central, when `h` maps the walk onto the
walk from `node (h x)` (the induction of Gonthier's `embedqz_central`). -/
private lemma walkq_edgeCentral (q : Question) : ∀ x, Gc.kernel rc x →
    Gc.kernel rc (Gc.edge x) → x ∈ edgeCentral h →
    (∀ z ∈ Gc.walkq (Gc.node x) q, Gc.kernel rc z) →
    (Gc.walkq (Gc.node x) q).map h = Gm.walkq (Gm.node (h x)) q →
    ∀ z ∈ Gc.walkq (Gc.node x) q, z ∈ edgeCentral h := by
  have hxc : ∀ {x : Gc.Dart}, x ∈ edgeCentral h → h (Gc.edge x) = Gm.edge (h x) :=
    fun hx => hx
  induction q with
  | ask0 => intro x _ _ _ _ _ z hz; simp [walkq] at hz
  | ask1 qa =>
    intro x hx _ _ hk hmap z hz
    simp only [walkq, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    simp only [walkq, List.mem_singleton] at hz
    subst hz
    exact node_mem_edgeCentral hface hx hmap
  | askL qa ql ih =>
    intro x hx hex hcx hk hmap z hz
    simp only [walkq, List.map_cons, List.cons.injEq] at hmap
    simp only [walkq, List.mem_cons] at hk hz
    have hkn : Gc.kernel rc (Gc.node x) := hk _ (Or.inl rfl)
    have hcn := node_mem_edgeCentral hface hx hmap.1
    rcases hz with rfl | hz
    · exact hcn
    have hk' : Gc.kernel rc (Gc.edge (Gc.node (Gc.node x))) := kernel_edge_node.2 hkn
    have hek' : Gc.kernel rc (Gc.edge (Gc.edge (Gc.node (Gc.node x)))) := by
      rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx, kernel_face]
      exact hex
    have hv : h (Gc.edge (Gc.node (Gc.node x))) =
        Gm.edge (Gm.node (Gm.node (h x))) := by
      rw [h_eq_of_kernel hface hk', face_edge_node, hmap.1]
    have hc' : Gc.edge (Gc.node (Gc.node x)) ∈ edgeCentral h := by
      change h (Gc.edge (Gc.edge (Gc.node (Gc.node x)))) = _
      rw [hGc.plain.edge_edge, hv, node_node_of_kernel hGc hx, hface _ hex, hxc hcx,
        hGm.plain.edge_edge, hGm.cubic.node_node]
    refine ih _ hk' hek' hc' (fun z hz => hk z (Or.inr hz)) ?_ z hz
    rw [hv]
    exact hmap.2
  | askR qa qr ih =>
    intro x hx hex hcx hk hmap z hz
    simp only [walkq, List.map_cons, List.cons.injEq] at hmap
    simp only [walkq, List.mem_cons] at hk hz
    have hkn : Gc.kernel rc (Gc.node x) := hk _ (Or.inl rfl)
    have hcn := node_mem_edgeCentral hface hx hmap.1
    rcases hz with rfl | hz
    · exact hcn
    have hk' : Gc.kernel rc (Gc.edge (Gc.node x)) := kernel_edge_node.2 hx
    have hek' : Gc.kernel rc (Gc.edge (Gc.edge (Gc.node x))) := by
      rw [hGc.plain.edge_edge]; exact hkn
    have hc' := edge_mem_edgeCentral hGm hGc hcn
    refine ih _ hk' hek' hc' (fun z hz => hk z (Or.inr hz)) ?_ z hz
    rw [hxc hcn, hmap.1]
    exact hmap.2
  | askLR qa ql qr ihl ihr =>
    intro x hx hex hcx hk hmap z hz
    simp only [walkq, List.map_cons, List.cons.injEq, List.map_append] at hmap
    obtain ⟨hmapl, hmapr⟩ := List.append_inj hmap.2 (by simp [length_walkq])
    simp only [walkq, List.mem_cons, List.mem_append] at hk hz
    have hkn : Gc.kernel rc (Gc.node x) := hk _ (Or.inl rfl)
    have hcn := node_mem_edgeCentral hface hx hmap.1
    rcases hz with rfl | hz | hz
    · exact hcn
    · have hk' : Gc.kernel rc (Gc.edge (Gc.node (Gc.node x))) := kernel_edge_node.2 hkn
      have hek' : Gc.kernel rc (Gc.edge (Gc.edge (Gc.node (Gc.node x)))) := by
        rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx, kernel_face]
        exact hex
      have hv : h (Gc.edge (Gc.node (Gc.node x))) =
          Gm.edge (Gm.node (Gm.node (h x))) := by
        rw [h_eq_of_kernel hface hk', face_edge_node, hmap.1]
      have hc' : Gc.edge (Gc.node (Gc.node x)) ∈ edgeCentral h := by
        change h (Gc.edge (Gc.edge (Gc.node (Gc.node x)))) = _
        rw [hGc.plain.edge_edge, hv, node_node_of_kernel hGc hx, hface _ hex, hxc hcx,
          hGm.plain.edge_edge, hGm.cubic.node_node]
      refine ihl _ hk' hek' hc' (fun z hz => hk z (Or.inr (Or.inl hz))) ?_ z hz
      rw [hv]
      exact hmapl
    · have hk' : Gc.kernel rc (Gc.edge (Gc.node x)) := kernel_edge_node.2 hx
      have hek' : Gc.kernel rc (Gc.edge (Gc.edge (Gc.node x))) := by
        rw [hGc.plain.edge_edge]; exact hkn
      have hc' := edge_mem_edgeCentral hGm hGc hcn
      refine ihr _ hk' hek' hc' (fun z hz => hk z (Or.inr (Or.inr hz))) ?_ z hz
      rw [hxc hcn, hmap.1]
      exact hmapr
  | askLL qa ql ih =>
    intro x hx hex hcx hk hmap z hz
    simp only [walkq, List.map_cons, List.cons.injEq] at hmap
    simp only [walkq, List.mem_cons] at hk hz
    have hke : Gc.kernel rc (Gc.edge (Gc.node (Gc.qstepL (Gc.node x)))) := hk _ (Or.inl rfl)
    have hg := node_qstepL_node_c hGc hx hex
    have hkg : Gc.kernel rc (Gc.node (Gc.qstepL (Gc.node x))) := by
      rw [hg, kernel_face, kernel_face]; exact hex
    have hce : Gc.edge (Gc.node (Gc.qstepL (Gc.node x))) ∈ edgeCentral h := by
      change h (Gc.edge (Gc.edge (Gc.node (Gc.qstepL (Gc.node x))))) = _
      rw [hGc.plain.edge_edge, hmap.1, hGm.plain.edge_edge, node_qstepL_node_m hGm, hg,
        hface _ (by rw [kernel_face]; exact hex), hface _ hex, hxc hcx]
    rcases hz with rfl | hz
    · exact hce
    refine ih _ hke (by rw [hGc.plain.edge_edge]; exact hkg) hce
      (fun z hz => hk z (Or.inr hz)) ?_ z hz
    rw [hmap.1]
    exact hmap.2
  | askRR qa qr ih =>
    intro x hx hex hcx hk hmap z hz
    simp only [walkq, List.map_cons, List.cons.injEq] at hmap
    simp only [walkq, List.mem_cons] at hk hz
    have hke : Gc.kernel rc (Gc.qstepR (Gc.node x)) := hk _ (Or.inl rfl)
    have hfe : Gc.face (Gc.edge (Gc.qstepR (Gc.node x))) = Gc.edge (Gc.node x) := by
      unfold qstepR; rw [face_edge_node]
    have hkee : Gc.kernel rc (Gc.edge (Gc.qstepR (Gc.node x))) := by
      rw [← kernel_face, hfe]; exact kernel_edge_node.2 hx
    have hce : Gc.qstepR (Gc.node x) ∈ edgeCentral h := by
      change h (Gc.edge (Gc.qstepR (Gc.node x))) = Gm.edge (h (Gc.qstepR (Gc.node x)))
      rw [h_eq_of_kernel hface hkee, hfe, h_eq_of_kernel hface (kernel_edge_node.2 hx),
        face_edge_node, hmap.1]
      rfl
    rcases hz with rfl | hz
    · exact hce
    refine ih _ hkee (by rw [hGc.plain.edge_edge]; exact hke)
      (edge_mem_edgeCentral hGm hGc hce) (fun z hz => hk z (Or.inr hz)) ?_ z hz
    rw [hxc hce, hmap.1]
    exact hmap.2

/-- Reachability across `S`: `node (face x) :: p ++ [y]` is an `rlink`-chain for some `p ⊆ S`
(the condition `RlinkConnected` asks for all `x y ∈ S`). -/
private def Reach (G : Hypermap) (S : Set G.Dart) (x y : G.Dart) : Prop :=
  ∃ p : List G.Dart, List.IsChain G.rlink (G.node (G.face x) :: (p ++ [y])) ∧ ∀ z ∈ p, z ∈ S

omit hface in
private lemma reach_of_cface {G : Hypermap} {S : Set G.Dart} {x y : G.Dart} (hxy : G.cface x y) :
    Reach G S x y :=
  ⟨[], by simpa [rlink, edge_node_face] using hxy, by simp⟩

omit hface in
private lemma reach_cross {G : Hypermap} {S : Set G.Dart} {x y z : G.Dart} (hz : z ∈ S)
    (hxz : G.cface x z) (hzy : G.cface (G.edge z) y) : Reach G S x y :=
  ⟨[z], by simpa [rlink, edge_node_face, List.isChain_cons_cons] using ⟨hxz, hzy⟩, by simpa⟩

omit hface in
private lemma reach_trans {G : Hypermap} {S : Set G.Dart} {x y z : G.Dart} (hxy : Reach G S x y)
    (hyz : Reach G S y z) : Reach G S x z := by
  obtain ⟨p, hp, hpS⟩ := hxy
  obtain ⟨q, hq, hqS⟩ := hyz
  refine ⟨p ++ q, ?_, fun w hw => (List.mem_append.1 hw).elim (hpS w) (hqS w)⟩
  rw [← List.cons_append] at hp
  rw [show G.node (G.face y) :: (q ++ [z]) = [G.node (G.face y)] ++ (q ++ [z]) from rfl] at hq
  rw [List.isChain_append] at hp hq
  rw [show G.node (G.face x) :: (p ++ q ++ [z]) = (G.node (G.face x) :: p) ++ (q ++ [z]) by simp,
    List.isChain_append]
  refine ⟨hp.1, hq.2.1, fun a ha b hb => ?_⟩
  have h1 : G.rlink a y := hp.2.2 a ha y (by simp)
  have h2 : G.rlink (G.node (G.face y)) b := hq.2.2 _ (by simp) b hb
  simp only [rlink, edge_node_face] at h1 h2 ⊢
  exact cface_trans h1 h2

/-- `x` is connected both ways to the base dart `x0` across `S`. -/
private def Conn (G : Hypermap) (S : Set G.Dart) (x0 x : G.Dart) : Prop :=
  Reach G S x x0 ∧ Reach G S x0 x

omit hface in
private lemma conn_cface {G : Hypermap} {S : Set G.Dart} {x0 x y : G.Dart} (hx : Conn G S x0 x)
    (hxy : G.cface x y) : Conn G S x0 y :=
  ⟨reach_trans (reach_of_cface (cface_symm hxy)) hx.1, reach_trans hx.2 (reach_of_cface hxy)⟩

omit hface in
private lemma conn_edge {G : Hypermap} (hp : G.Plain) {S : Set G.Dart} {x0 w : G.Dart}
    (hw : Conn G S x0 w) (hwS : w ∈ S) (hewS : G.edge w ∈ S) : Conn G S x0 (G.edge w) :=
  ⟨reach_trans (reach_cross hewS (G.cface_refl _) (by rw [hp.edge_edge]; exact G.cface_refl _))
      hw.1,
    reach_trans hw.2 (reach_cross hwS (G.cface_refl _) (G.cface_refl _))⟩

omit hface in
include hGm hGc in
private lemma conn_node {x0 x : Gc.Dart}
    (hx : Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 x) (hkx : Gc.kernel rc x)
    (hn : Gc.node x ∈ {x | Gc.kernel rc x} ∩ edgeCentral h) :
    Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 (Gc.node x) := by
  have hw : Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 (Gc.edge (Gc.node x)) := by
    refine conn_cface hx (cface_symm ?_)
    have := Gc.cface_face (Gc.edge (Gc.node x))
    rwa [face_edge_node] at this
  have := conn_edge hGc.plain hw ⟨kernel_edge_node.2 hkx, edge_mem_edgeCentral hGm hGc hn.2⟩
    (by rw [hGc.plain.edge_edge]; exact hn)
  rwa [hGc.plain.edge_edge] at this

omit hface in
include hGm hGc in
/-- The darts of a question walk from `node x` are connected to the base dart (the induction
of Gonthier's `embedqz_rlinked`). -/
private lemma walkq_conn {x0 : Gc.Dart} (q : Question) : ∀ x,
    Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 x →
    Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 (Gc.edge x) →
    Gc.kernel rc x → Gc.kernel rc (Gc.edge x) →
    (∀ z ∈ Gc.walkq (Gc.node x) q, z ∈ {x | Gc.kernel rc x} ∩ edgeCentral h) →
    ∀ z ∈ Gc.walkq (Gc.node x) q, Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 z := by
  have hfe : ∀ y : Gc.Dart, Gc.cface (Gc.edge (Gc.node y)) y := fun y => by
    have := Gc.cface_face (Gc.edge (Gc.node y))
    rwa [face_edge_node] at this
  induction q with
  | ask0 => intro x _ _ _ _ _ z hz; simp [walkq] at hz
  | ask1 qa =>
    intro x hcx _ hx _ hS z hz
    simp only [walkq, List.mem_singleton] at hS hz
    subst hz
    exact conn_node hGm hGc hcx hx (hS _ rfl)
  | askL qa ql ih =>
    intro x hcx hcex hx hex hS z hz
    simp only [walkq, List.mem_cons] at hS hz
    have hcn := conn_node hGm hGc hcx hx (hS _ (Or.inl rfl))
    rcases hz with rfl | hz
    · exact hcn
    have hkn : Gc.kernel rc (Gc.node x) := (hS _ (Or.inl rfl)).1
    refine ih _ (conn_cface hcn (cface_symm (hfe _))) ?_ (kernel_edge_node.2 hkn) ?_
      (fun z hz => hS z (Or.inr hz)) z hz
    · rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx]
      exact conn_cface hcex (Gc.cface_face _)
    · rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx, kernel_face]; exact hex
  | askR qa qr ih =>
    intro x hcx hcex hx hex hS z hz
    simp only [walkq, List.mem_cons] at hS hz
    have hcn := conn_node hGm hGc hcx hx (hS _ (Or.inl rfl))
    rcases hz with rfl | hz
    · exact hcn
    refine ih _ (conn_cface hcx (cface_symm (hfe _))) (by rw [hGc.plain.edge_edge]; exact hcn)
      (kernel_edge_node.2 hx) (by rw [hGc.plain.edge_edge]; exact (hS _ (Or.inl rfl)).1)
      (fun z hz => hS z (Or.inr hz)) z hz
  | askLR qa ql qr ihl ihr =>
    intro x hcx hcex hx hex hS z hz
    simp only [walkq, List.mem_cons, List.mem_append] at hS hz
    have hcn := conn_node hGm hGc hcx hx (hS _ (Or.inl rfl))
    have hkn : Gc.kernel rc (Gc.node x) := (hS _ (Or.inl rfl)).1
    rcases hz with rfl | hz | hz
    · exact hcn
    · refine ihl _ (conn_cface hcn (cface_symm (hfe _))) ?_ (kernel_edge_node.2 hkn) ?_
        (fun z hz => hS z (Or.inr (Or.inl hz))) z hz
      · rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx]
        exact conn_cface hcex (Gc.cface_face _)
      · rw [hGc.plain.edge_edge, node_node_of_kernel hGc hx, kernel_face]; exact hex
    · exact ihr _ (conn_cface hcx (cface_symm (hfe _))) (by rw [hGc.plain.edge_edge]; exact hcn)
        (kernel_edge_node.2 hx) (by rw [hGc.plain.edge_edge]; exact hkn)
        (fun z hz => hS z (Or.inr (Or.inr hz))) z hz
  | askLL qa ql ih =>
    intro x hcx hcex hx hex hS z hz
    simp only [walkq, List.mem_cons] at hS hz
    have heS := hS _ (Or.inl rfl)
    have hg := node_qstepL_node_c hGc hx hex
    have hcg : Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0
        (Gc.node (Gc.qstepL (Gc.node x))) := by
      rw [hg]
      exact conn_cface (conn_cface hcex (Gc.cface_face _)) (Gc.cface_face _)
    have hgS : Gc.node (Gc.qstepL (Gc.node x)) ∈ {x | Gc.kernel rc x} ∩ edgeCentral h := by
      refine ⟨show Gc.kernel rc _ by rw [hg, kernel_face, kernel_face]; exact hex, ?_⟩
      have := edge_mem_edgeCentral hGm hGc heS.2
      rwa [hGc.plain.edge_edge] at this
    have hce := conn_edge hGc.plain hcg hgS heS
    rcases hz with rfl | hz
    · exact hce
    exact ih _ hce (by rw [hGc.plain.edge_edge]; exact hcg) heS.1
      (by rw [hGc.plain.edge_edge]; exact hgS.1) (fun z hz => hS z (Or.inr hz)) z hz
  | askRR qa qr ih =>
    intro x hcx hcex hx hex hS z hz
    simp only [walkq, List.mem_cons] at hS hz
    have heS := hS _ (Or.inl rfl)
    have hfe' : Gc.face (Gc.edge (Gc.qstepR (Gc.node x))) = Gc.edge (Gc.node x) := by
      unfold qstepR; rw [face_edge_node]
    have hkee : Gc.kernel rc (Gc.edge (Gc.qstepR (Gc.node x))) := by
      rw [← kernel_face, hfe']; exact kernel_edge_node.2 hx
    have heeS : Gc.edge (Gc.qstepR (Gc.node x)) ∈ {x | Gc.kernel rc x} ∩ edgeCentral h :=
      ⟨hkee, edge_mem_edgeCentral hGm hGc heS.2⟩
    have hce : Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0 (Gc.qstepR (Gc.node x)) :=
      conn_node hGm hGc (conn_cface hcx (cface_symm (hfe _))) (kernel_edge_node.2 hx) heS
    rcases hz with rfl | hz
    · exact hce
    exact ih _ (conn_edge hGc.plain hce heS heeS) (by rw [hGc.plain.edge_edge]; exact hce) hkee
      (by rw [hGc.plain.edge_edge]; exact heS.1) (fun z hz => hS z (Or.inr hz)) z hz

end Walks

private lemma eq_askR_of_isQuizR {qz : Quiz} (h : isQuizR qz = true) :
    ∃ a0 q01 a1 q10, qz = .mk (.askR a0 q01) (.askR a1 q10) := by
  rcases qz with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;> simp_all [isQuizR, isQaskR]

/-- `embedqz` maps the walk of a valid quiz onto its walk in `Gm`. -/
private lemma embedqz_map_walkqz (hqz : ValidQuiz rc x0c qz) :
    (Gc.walkqz x0c qz).map (embedqz x0m x0c qz) = Gm.walkqz x0m qz := by
  refine List.ext_getElem (by rw [List.length_map, length_walkqz_eq]) fun i hi hi' => ?_
  rw [List.getElem_map, embedqz_walkqz_getElem hqz]

section Split

variable {h : Gc.Dart → Gm.Dart} {a0 a1 : Qarity} {q01 q10 : Question}

private lemma central_of_split (hGm : Gm.PlainCubic) (hGc : Gc.PlainQuasicubic rc)
    (hface : ∀ x, Gc.kernel rc x → h (Gc.face x) = Gm.face (h x))
    (hk : ∀ z ∈ Gc.walkqz x0c (.mk (.askR a0 q01) (.askR a1 q10)), Gc.kernel rc z)
    (hmap : (Gc.walkqz x0c (.mk (.askR a0 q01) (.askR a1 q10))).map h =
      Gm.walkqz x0m (.mk (.askR a0 q01) (.askR a1 q10))) :
    ∀ z ∈ Gc.walkqz x0c (.mk (.askR a0 q01) (.askR a1 q10)), z ∈ edgeCentral h := by
  simp only [walkqz, walkq, List.map_append, List.map_cons] at hmap hk ⊢
  obtain ⟨h0, h1⟩ := List.append_inj hmap (by simp [length_walkq])
  simp only [List.cons.injEq] at h0 h1
  simp only [List.mem_append, List.mem_cons] at hk ⊢
  simp only [qstepR, hGc.plain.edge_edge, hGm.plain.edge_edge] at h0 h1 hk ⊢
  have hc0 : x0c ∈ edgeCentral h := by
    change h (Gc.edge x0c) = Gm.edge (h x0c)
    rw [h1.1, h0.1]
  have hce0 := edge_mem_edgeCentral hGm hGc hc0
  have hk0 : Gc.kernel rc x0c := hk _ (Or.inl (Or.inl rfl))
  have hke0 : Gc.kernel rc (Gc.edge x0c) := hk _ (Or.inr (Or.inl rfl))
  rintro z ((rfl | hz) | (rfl | hz))
  · exact hc0
  · refine walkq_edgeCentral hGm hGc hface q01 _ hke0 (by rw [hGc.plain.edge_edge]; exact hk0)
      hce0 (fun z hz => hk z (Or.inl (Or.inr hz))) ?_ z hz
    rw [h1.1]; exact h0.2
  · exact hce0
  · refine walkq_edgeCentral hGm hGc hface q10 _ hk0 hke0 hc0
      (fun z hz => hk z (Or.inr (Or.inr hz))) ?_ z hz
    rw [h0.1]; exact h1.2

private lemma conn_of_split (hGm : Gm.PlainCubic) (hGc : Gc.PlainQuasicubic rc)
    (hS : ∀ z ∈ Gc.walkqz x0c (.mk (.askR a0 q01) (.askR a1 q10)),
      z ∈ {x | Gc.kernel rc x} ∩ edgeCentral h) :
    ∀ z ∈ Gc.walkqz x0c (.mk (.askR a0 q01) (.askR a1 q10)),
      Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0c z := by
  simp only [walkqz, walkq, List.mem_append, List.mem_cons] at hS ⊢
  simp only [qstepR, hGc.plain.edge_edge] at hS ⊢
  have hS0 := hS _ (Or.inl (Or.inl rfl))
  have hSe0 := hS _ (Or.inr (Or.inl rfl))
  have hc0 : Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0c x0c :=
    ⟨reach_of_cface (Gc.cface_refl _), reach_of_cface (Gc.cface_refl _)⟩
  have hce0 := conn_edge hGc.plain hc0 hS0 hSe0
  rintro z ((rfl | hz) | (rfl | hz))
  · exact hc0
  · exact walkq_conn hGm hGc q01 _ hce0 (by rw [hGc.plain.edge_edge]; exact hc0) hSe0.1
      (by rw [hGc.plain.edge_edge]; exact hS0.1) (fun z hz => hS z (Or.inl (Or.inr hz))) z hz
  · exact hce0
  · exact walkq_conn hGm hGc q10 _ hc0 hce0 hS0.1 hSe0.1
      (fun z hz => hS z (Or.inr (Or.inr hz))) z hz

end Split

/-- **Edge-central walk** (Gonthier's `embedqz_central`): the darts of the walk of a valid quiz
are edge-central for `embedqz`. -/
theorem embedqz_central (hGm : Gm.PlainCubic) (hGc : Gc.PlainQuasicubic rc)
    (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) :
    ∀ z ∈ Gc.walkqz x0c qz, z ∈ edgeCentral (embedqz x0m x0c qz) := by
  have hface := embedqz_face hqz hfit
  have hmap := embedqz_map_walkqz (x0m := x0m) hqz
  have hk : ∀ z ∈ Gc.walkqz x0c qz, Gc.kernel rc z :=
    fun z hz => (hqz.fband_iff z).1 (fband_of_mem hz)
  obtain ⟨a0, q01, a1, q10, rfl⟩ := eq_askR_of_isQuizR hqz.quizR
  generalize embedqz x0m x0c _ = h at hface hmap ⊢
  exact central_of_split hGm hGc hface hk hmap

/-- **Rlink-connectedness** (Gonthier's `embedqz_rlinked`): the edge-central darts of the kernel
are `rlink`-connected. -/
theorem embedqz_rlinked (hGm : Gm.PlainCubic) (hGc : Gc.PlainQuasicubic rc)
    (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) :
    Gc.RlinkConnected ({x | Gc.kernel rc x} ∩ edgeCentral (embedqz x0m x0c qz)) := by
  have hc := embedqz_central hGm hGc hqz hfit
  have hband := hqz.fband_iff
  have hS : ∀ z ∈ Gc.walkqz x0c qz, z ∈ {x | Gc.kernel rc x} ∩ edgeCentral (embedqz x0m x0c qz) :=
    fun z hz => ⟨(hqz.fband_iff z).1 (fband_of_mem hz), hc z hz⟩
  obtain ⟨a0, q01, a1, q10, rfl⟩ := eq_askR_of_isQuizR hqz.quizR
  generalize embedqz x0m x0c _ = h at hS ⊢
  have hconn := conn_of_split hGm hGc hS
  have hconn' : ∀ y, y ∈ {x | Gc.kernel rc x} ∩ edgeCentral h →
      Conn Gc ({x | Gc.kernel rc x} ∩ edgeCentral h) x0c y := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (hband y).2 hy.1
    exact conn_cface (hconn z hz) (cface_symm hyz)
  intro y1 hy1 y2 hy2
  exact reach_trans (hconn' y1 hy1).1 (hconn' y2 hy2).2

/-- **Quiz preembedding** (Gonthier's `quiz_preembedding`): for a configuration `Gc` that is
plain and quasicubic for its ring `rc` (`hGc`), a quiz valid for `rc` that also fits a plain
cubic map `Gm` at `x0m` yields a preembedding of the kernel of `rc` into `Gm`. -/
theorem quiz_preembedding {Gm Gc : Hypermap} {rc : List Gc.Dart} (hGm : Gm.PlainCubic)
    (hGc : Gc.PlainQuasicubic rc) {x0m : Gm.Dart} {x0c : Gc.Dart} {qz : Quiz}
    (hqz : ValidQuiz rc x0c qz) (hfit : Gm.Fitqz x0m qz) :
    Preembedding {x | Gc.kernel rc x} (embedqz x0m x0c qz) where
  face x hx := embedqz_face hqz hfit x hx
  arity x hx := embedqz_arity hqz hfit x hx
  cover x hx := by
    obtain ⟨y, hy, hxy⟩ := (hqz.fband_iff x).2 hx
    exact ⟨y, hxy, embedqz_central hGm hGc hqz hfit y hy⟩
  rlinked := embedqz_rlinked hGm hGc hqz hfit

end QuizEmbedding

end Hypermap

end MetaMathlibExt.FourColor
