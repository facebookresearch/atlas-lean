/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/cfquiz.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfContractValid
public import MathlibExt.Combinatorics.FourColor.CfMapLemmas
public import MathlibExt.Combinatorics.FourColor.Quiz

/-!
# Compiling configurations into quizzes

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfquiz.v`).

`cfquiz cf` compiles the construction program of a configuration into a quiz that tests for an
occurrence of the configuration. The program is walked backwards, keeping one question per dart
of the current submap ring, covering the kernel faces already disjoint from that ring; questions
are linked into trees as the ring shrinks, ending with the two questions of the quiz. Along the
way the arities of ring regions are checked to lie in `[3, 6]`, and the kernel is checked to have
radius at most `2` (`cpradius2`). The procedure is valid but not complete; any failure yields the
invalid quiz `noquiz`.

## Main definitions

* `RingQuestion`: a question rooted at a ring dart, with its outer arity and kernel flag.
* `cpradius2`: the kernel of a program's map has radius at most `2`.
* `cfquiz`: the quiz of a configuration.

## Main statements

* `embeddable_cfquiz`: a configuration whose quiz is not `noquiz` is embeddable with its ring.
* `valid_cfquiz`: such a configuration has a dart at which its quiz is valid for its ring.

The soundness proof follows Gonthier's section `ConfigQuiz` (`cp_ok`, `cpradius2P`, `cfquizP`).
Instead of the injection `injcp` of each intermediate map into the final one, the induction of
`cfquizP` carries any embedding with the properties of `injcp` that the proof uses, composing it
with the dart injections of the `Y` and `H` steps.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Ring questions** (Gonthier's `ring_question`): the question testing the kernel faces seen
from a dart of the perimeter ring of an intermediate map, the number `outerArity` of faces
adjacent to that dart outside the submap, and a flag `isKernel` set when the dart lies in the
kernel of the final map. -/
structure RingQuestion where
  /-- The dart lies in the kernel of the final map. -/
  isKernel : Bool
  /-- The number of faces adjacent to the dart outside the submap. -/
  outerArity : ℕ
  /-- The question rooted at the node of the dart. -/
  question : Question

/-- `smallQarity a` (Gonthier's `small_qarity`) is the `Qarity` of `a + 2` when `a + 2 ∈ [5, 8]`,
`qa10` when `a = 7`, and `qa9` otherwise. -/
def smallQarity : ℕ → Qarity
  | 3 => .qa5 | 4 => .qa6 | 5 => .qa7 | 6 => .qa8 | 7 => .qa10 | _ => .qa9

/-- `badSmallArity qa` (Gonthier's `bad_small_arity`): `qa ∈ {9, 10, 11}`. -/
def badSmallArity : Qarity → Bool
  | .qa9 | .qa10 | .qa11 => true
  | _ => false

/-- `largeQarity a` (Gonthier's `large_qarity`) is the `Qarity` of `a + 2`, for `a ≤ 9`. -/
def largeQarity : ℕ → Qarity
  | 7 => .qa9 | 8 => .qa10 | 9 => .qa11 | a => smallQarity a

/-- `badRingArity a` (Gonthier's `bad_ring_arity`): `a + 2 ∉ [3, 6]`, that is `a = 0 ∨ 5 ≤ a`. -/
def badRingArity : ℕ → Bool
  | 0 => true
  | n => decide (5 ≤ n)

/-- The invalid quiz, `mk ask0 ask0` (it fails `isQuizR`). -/
def noquiz : Quiz := .mk .ask0 .ask0

/-- The ring question sequence after a `Y` step (Gonthier's `rqs_Y`), when the previous sequence
was `rq1 :: _ :: rq3 :: qs` and `q1'` is the new question for the first ring dart. -/
def rqsY (rq1 rq3 : RingQuestion) (qs : List RingQuestion) (q1' : Question) :
    List RingQuestion :=
  ⟨rq1.isKernel, rq1.outerArity + 1, q1'⟩ :: ⟨rq3.isKernel, rq3.outerArity + 1, rq3.question⟩ :: qs

/-- The `Y` step of quiz compilation (Gonthier's `cfquiz_Y`): computes the question of the first
ring dart from the first two ring questions and passes it to `rqs'`, or fails with `[]`. -/
def cfquizY (rq1 rq2 : RingQuestion) (rqs' : Question → List RingQuestion) :
    List RingQuestion :=
  let q1 := rq1.question
  let q2 := rq2.question
  let a2 := rq2.outerArity
  if rq2.isKernel then
    let qa2 := smallQarity a2
    if badSmallArity qa2 then [] else
    rqs' (match q1, q2 with
      | .ask0, .ask0 => .ask1 qa2
      | .ask0, _ => .askL qa2 q2
      | _, .ask0 => .askR qa2 q1
      | _, _ => .askLR qa2 q2 q1)
  else
    if badRingArity a2 then [] else
    match q1, q2 with
    | .ask0, .ask0 => rqs' .ask0
    | .askR qa1 q1r, .ask0 => rqs' (.askRR qa1 q1r)
    | .ask0, .askL qa1 q1l => rqs' (.askLL qa1 q1l)
    | _, _ => []

/-- The ring question sequence after an `H` step (Gonthier's `rqs_H`). -/
def rqsH (rq1 rq3 : RingQuestion) (qs : List RingQuestion) (q1' q2' : Question) :
    List RingQuestion :=
  ⟨rq1.isKernel, rq1.outerArity + 1, q1'⟩ :: ⟨true, 1, q2'⟩ ::
    ⟨rq3.isKernel, rq3.outerArity + 1, rq3.question⟩ :: qs

/-- The `H` step of quiz compilation (Gonthier's `cfquiz_H`). -/
def cfquizH (rq1 rq2 : RingQuestion) (rqs' : Question → Question → List RingQuestion) :
    List RingQuestion :=
  let q1 := rq1.question
  let q2 := rq2.question
  let a2 := rq2.outerArity
  if rq2.isKernel then
    let qa2 := smallQarity (a2 + 1)
    if badSmallArity qa2 then [] else
    match q1, q2, rq1.isKernel with
    | .ask0, .ask0, true => rqs' (.ask1 qa2) q2
    | .ask0, .ask0, _ => rqs' q1 (.ask1 qa2)
    | .ask0, _, _ => rqs' q1 (.askL qa2 q2)
    | _, .ask0, _ => rqs' (.askR qa2 q1) q2
    | _, _, _ => []
  else
    if badRingArity (a2 + 1) then [] else
    match q1, q2 with
    | .ask0, .ask0 => rqs' q1 q2
    | _, _ => []

/-- **Recursive quiz compilation** (Gonthier's `cfquiz_rec`): from the ring questions `qs` of the
submap built by the end of the program and the remaining steps `cp`, compute the quiz; the
initial two-dart map yields `mk (askR qa1 q2) (askR qa2 q1)`. -/
def cfquizRec : List RingQuestion → Cprog → Quiz
  | rq1 :: rq2 :: _, [] =>
    if !(rq1.isKernel && rq2.isKernel) then noquiz else
    let qa1 := largeQarity (rq1.outerArity - 1)
    let qa2 := smallQarity (rq2.outerArity - 1)
    if !(qa1.toNat == rq1.outerArity + 1) || badSmallArity qa2 then noquiz else
    .mk (.askR qa1 rq2.question) (.askR qa2 rq1.question)
  | qs@(rq1 :: rq2 :: rq3 :: qs'), s :: cp' =>
    match s with
    | .r n => cfquizRec (rotr n qs) cp'
    | .y => cfquizRec (cfquizY rq1 rq2 (rqsY rq1 rq3 qs')) cp'
    | .h => cfquizRec (cfquizH rq1 rq2 (rqsH rq1 rq3 qs')) cp'
    | _ => noquiz
  | _, _ => noquiz

/-- **Radius two** (Gonthier's `cpradius2`): for some kernel face index `i' < i`, the faces at
distance at most `2` from face `i'` (two `cpadj` steps from `cfmask1 cp i'`) cover the kernel. -/
def cpradius2 (cp : Cprog) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    let cm0 := cfmask1 cp i
    let mk1 := (cpadj cm0 cp).kernel
    let mk2 := (cpadj ⟨cm0.ring, mk1⟩ cp).kernel
    if mk2.all id then true else cpradius2 cp i

/-- **Configuration quiz** (Gonthier's `cfquiz`): `cfquizRec` run on `cprsize` empty ring
questions and the program of `cf`, provided its kernel has radius at most `2`; `noquiz`
otherwise. -/
def cfquiz (cf : Config) : Quiz :=
  if cpradius2 cf.prog (cpksize cf.prog) then
    cfquizRec (List.replicate (cprsize cf.prog) ⟨false, 0, .ask0⟩) cf.prog
  else noquiz

/-! ## Soundness -/

namespace Hypermap

variable {G : Hypermap}

/-! ### Face classes and simple lists -/

/-- The face class of a dart: `fcls G x = ⟦x⟧`, in the quotient of the darts by `cface`. -/
private noncomputable abbrev fcls (G : Hypermap) (x : G.Dart) :
    Quotient (Equiv.Perm.SameCycle.setoid G.facePerm) :=
  Quotient.mk _ x

private lemma fcls_eq {x y : G.Dart} : fcls G x = fcls G y ↔ G.cface x y := Quotient.eq

private lemma simple_iff_nodup (p : List G.Dart) : G.Simple p ↔ (p.map (fcls G)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  simp only [Simple, ne_eq, fcls_eq]

private lemma fband_iff_mem_map (p : List G.Dart) (x : G.Dart) :
    G.fband p x ↔ fcls G x ∈ p.map (fcls G) := by
  simp only [fband, List.mem_map, fcls_eq]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, cface_symm h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, cface_symm h⟩⟩

open Classical in
/-- Gonthier's `eq_simple`: lists with the same face band and the same length are simple
together. -/
private lemma simple_of_fband_iff {p q : List G.Dart} (hq : G.Simple q)
    (hf : ∀ x, G.fband p x ↔ G.fband q x) (hl : p.length = q.length) : G.Simple p := by
  rw [simple_iff_nodup] at hq ⊢
  have hset : (p.map (fcls G)).toFinset = (q.map (fcls G)).toFinset := by
    ext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    simp only [List.mem_toFinset]
    rw [← fband_iff_mem_map, ← fband_iff_mem_map]
    exact hf x
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [← List.card_toFinset, hset, List.toFinset_card_of_nodup hq, List.length_map,
    List.length_map, hl]

private lemma simple_append_iff {p q : List G.Dart} :
    G.Simple (p ++ q) ↔ G.Simple p ∧ G.Simple q ∧ ∀ x ∈ p, ¬ G.fband q x := by
  simp only [Simple, List.pairwise_append, fband, not_exists, not_and]

private lemma fband_rot (n : ℕ) (p : List G.Dart) (x : G.Dart) :
    G.fband (rot n p) x ↔ G.fband p x :=
  fband_of_perm (rot_perm n p) x

private lemma simple_rot (n : ℕ) (p : List G.Dart) : G.Simple (rot n p) ↔ G.Simple p := by
  exact simple_of_perm _ (rot_perm n p)

open Classical in
/-- Gonthier's `predI_cface_simple`, as a finset count: in a simple list, a dart is face-linked
to one entry if it lies in the face band, and to none otherwise. -/
private lemma card_filter_cface_simple {s : List G.Dart} (hs : G.Simple s) (x : G.Dart) :
    (s.toFinset.filter (G.cface x)).card = if G.fband s x then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨y, hy, hxy⟩ := hx
    rw [Finset.card_eq_one]
    refine ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hy, hxy], fun z hz => ?_⟩⟩
    simp only [Finset.mem_filter, List.mem_toFinset] at hz
    exact hs.eq_of_cface hz.1 hy (cface_trans (cface_symm hz.2) hxy)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hxz
    exact hx ⟨z, List.mem_toFinset.1 hz, hxz⟩

/-! ### Ring question walks (Gonthier's section `RqsWalk`) -/

/-- **Ring question fit** (Gonthier's `rqs_fit`):
`rqsFit h (rq :: qs) (x :: p) = (arity (h x) = rq.outerArity + arity x ∧
Fitq (node (h x)) rq.question ∧ rqsFit h qs p)`, `rqsFit h [] [] = True`, and `False` when the
lengths differ. -/
private def rqsFit {G0 G : Hypermap} (h : G.Dart → G0.Dart) :
    List RingQuestion → List G.Dart → Prop
  | rq :: qs, x :: p => G0.arity (h x) = rq.outerArity + G.arity x ∧
      G0.Fitq (G0.node (h x)) rq.question ∧ rqsFit h qs p
  | [], [] => True
  | _, _ => False

/-- **Ring question walk** (Gonthier's `rqs_walk`):
`rqsWalk (rq :: qs) (u :: p) = ((if rq.isKernel then [u] else []) ++ walkq (node u) rq.question)
++ rqsWalk qs p`, and `[]` once either list is empty. -/
private def rqsWalk (G0 : Hypermap) : List RingQuestion → List G0.Dart → List G0.Dart
  | rq :: qs, u :: p => ((if rq.isKernel then [u] else []) ++ G0.walkq (G0.node u) rq.question) ++
      rqsWalk G0 qs p
  | _, _ => []

private lemma rqsFit_length {G0 G : Hypermap} {h : G.Dart → G0.Dart} :
    ∀ {qs : List RingQuestion} {p : List G.Dart}, rqsFit h qs p → qs.length = p.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, hf => by simp [rqsFit_length hf.2.2]
  | [], _ :: _, hf => hf.elim
  | _ :: _, [], hf => hf.elim

private lemma rqsFit_append {G0 G : Hypermap} {h : G.Dart → G0.Dart} :
    ∀ {qa qb : List RingQuestion} {A B : List G.Dart}, qa.length = A.length →
      (rqsFit h (qa ++ qb) (A ++ B) ↔ rqsFit h qa A ∧ rqsFit h qb B)
  | [], _, [], _, _ => by simp [rqsFit]
  | rq :: qa, qb, x :: A, B, hl => by
    simp only [List.cons_append, rqsFit]
    rw [rqsFit_append (by simpa using hl)]
    tauto
  | [], _, _ :: _, _, hl => by simp at hl
  | _ :: _, _, [], _, hl => by simp at hl

private lemma rqsWalk_append (G0 : Hypermap) :
    ∀ {qa qb : List RingQuestion} {A B : List G0.Dart}, qa.length = A.length →
      rqsWalk G0 (qa ++ qb) (A ++ B) = rqsWalk G0 qa A ++ rqsWalk G0 qb B
  | [], _, [], _, _ => by simp [rqsWalk]
  | rq :: qa, qb, x :: A, B, hl => by
    simp only [List.cons_append, rqsWalk]
    rw [rqsWalk_append G0 (by simpa using hl)]
    simp only [List.append_assoc]
  | [], _, _ :: _, _, hl => by simp at hl
  | _ :: _, _, [], _, hl => by simp at hl

/-- The darts of `G0` outside the image of `h`: `NotImage h u = ∀ x, h x ≠ u`. -/
private def NotImage {G0 G : Hypermap} (h : G.Dart → G0.Dart) (u : G0.Dart) : Prop := ∀ x, h x ≠ u

/-- **Proper ring questions** (Gonthier's `rqs_proper`): the ring questions fit the ring of `G`
embedded by `h`; the ring darts of `G0` outside the image of `h` and its face band have good ring
arity; the question walk followed by the ring of `G0` is simple, and its face band is the
complement of the image of `h` together with the face band of the image of the ring. -/
private structure RqsProper {G0 G : Hypermap} (x0' : G0.Dart) (x0 : G.Dart)
    (h : G.Dart → G0.Dart) (qs : List RingQuestion) : Prop where
  fit : rqsFit h qs (G.cpring x0)
  ring : ∀ u ∈ G0.cpring x0', NotImage h u → ¬ G0.fband ((G.cpring x0).map h) u →
    GoodRingArity u
  simple : G0.Simple (rqsWalk G0 qs ((G.cpring x0).map h) ++ G0.cpring x0')
  band : ∀ u, G0.fband (rqsWalk G0 qs ((G.cpring x0).map h) ++ G0.cpring x0') u ↔
    NotImage h u ∨ G0.fband ((G.cpring x0).map h) u

/-- The properties of an embedding `h` of an intermediate map into the final one that the
soundness proof uses (those of Gonthier's `injcp`): injective, commuting with `edge`, with `node`
off the ring, and preserving and reflecting `cface`. -/
private structure EmbedProps {G0 G : Hypermap} (x0 : G.Dart) (h : G.Dart → G0.Dart) : Prop where
  inj : Function.Injective h
  edge : ∀ x, h (G.edge x) = G0.edge (h x)
  node : ∀ x, x ∉ G.cpring x0 → h (G.node x) = G0.node (h x)
  cface : ∀ x y, G0.cface (h x) (h y) ↔ G.cface x y

private lemma isQuizR_noquiz : isQuizR noquiz = false := rfl

private lemma isQuizR_cfquizRec_nil : ∀ cp : Cprog, isQuizR (cfquizRec [] cp) = false
  | [] => rfl
  | _ :: _ => rfl

private lemma smallQarity_toNat {a : ℕ} (h : badSmallArity (smallQarity a) = false) :
    (smallQarity a).toNat = a + 2 := by
  match a, h with
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 0, h => simp [smallQarity, badSmallArity] at h
  | 1, h => simp [smallQarity, badSmallArity] at h
  | 2, h => simp [smallQarity, badSmallArity] at h
  | 7, h => simp [smallQarity, badSmallArity] at h
  | n + 8, h => simp [smallQarity, badSmallArity] at h

private lemma goodRingArity_of_badRingArity {G : Hypermap} {x : G.Dart}
    (h : badRingArity (G.arity x - 2) = false) : GoodRingArity x := by
  unfold GoodRingArity
  generalize G.arity x = n at h
  match n, h with
  | 3, _ | 4, _ | 5, _ | 6, _ => omega
  | 0, h | 1, h | 2, h => simp [badRingArity] at h
  | n + 7, h => simp [badRingArity] at h

private lemma cpmap0_arity (b : Bool) : cpmap0.arity b = 1 := Function.minimalPeriod_id

/-- The base case of Gonthier's `cfquizP`: for the two-dart initial map, the quiz built from the
two ring questions is valid for the final ring. -/
private lemma cfquizP_nil {G0 : Hypermap} {x0' : G0.Dart} {h : cpmap0.Dart → G0.Dart}
    (hh : EmbedProps true h) {qs : List RingQuestion} (hq : RqsProper x0' true h qs)
    (hR : isQuizR (cfquizRec qs []) = true) :
    (∀ u ∈ G0.cpring x0', GoodRingArity u) ∧
      ∃ x, ValidQuiz (G0.cpring x0') x (cfquizRec qs []) := by
  obtain ⟨hfit, hring, hsimp, hband⟩ := hq
  have h0 : cpmap0.cpring true = [false, true] := cpring0 true
  rw [h0] at hfit hring hsimp hband
  rcases qs with _ | ⟨⟨k1, a1, q1⟩, _ | ⟨⟨k2, a2, q2⟩, _ | ⟨rq3, qs3⟩⟩⟩ <;>
    simp only [rqsFit, and_false] at hfit
  simp only [cpmap0_arity] at hfit
  obtain ⟨ha1, hq1, ha2, hq2, -⟩ := hfit
  have hk : k1 = true ∧ k2 = true ∧ (largeQarity (a1 - 1)).toNat = a1 + 1 ∧
      badSmallArity (smallQarity (a2 - 1)) = false := by
    simp only [cfquizRec] at hR
    split_ifs at hR with h1 h2
    · simp [isQuizR_noquiz] at hR
    · simp [isQuizR_noquiz] at hR
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h1
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_or,
        not_not, Bool.not_eq_true] at h2
      exact ⟨h1.1, h1.2, by simpa using h2.1, h2.2⟩
  obtain ⟨rfl, rfl, hqa1, hqa2⟩ := hk
  have ha2pos : 1 ≤ a2 := by
    rcases Nat.eq_zero_or_pos a2 with rfl | h
    · simp [smallQarity, badSmallArity] at hqa2
    · exact h
  have hqa2' : (smallQarity (a2 - 1)).toNat = a2 + 1 := by
    rw [smallQarity_toNat hqa2]; omega
  have hqz : cfquizRec [⟨true, a1, q1⟩, ⟨true, a2, q2⟩] [] =
      .mk (.askR (largeQarity (a1 - 1)) q2) (.askR (smallQarity (a2 - 1)) q1) := by
    simp [cfquizRec, hqa1, hqa2]
  rw [hqz]
  simp only [List.map_cons, List.map_nil] at hsimp hband hring
  have he : G0.edge (h false) = h true := (hh.edge false).symm
  have he' : G0.edge (h true) = h false := (hh.edge true).symm
  set W := rqsWalk G0 [⟨true, a1, q1⟩, ⟨true, a2, q2⟩] [h false, h true] with hW
  have hWe : W = h false :: (G0.walkq (G0.node (h false)) q1 ++
      h true :: G0.walkq (G0.node (h true)) q2) := by
    simp [hW, rqsWalk]
  have hwz : G0.walkqz (h false) (.mk (.askR (largeQarity (a1 - 1)) q2)
      (.askR (smallQarity (a2 - 1)) q1)) = h false :: (G0.walkq (G0.node (h true)) q2 ++
        h true :: G0.walkq (G0.node (h false)) q1) := by
    simp [walkqz, walkq, qstepR, he, he']
  have hWz : ∀ u, G0.fband (G0.walkqz (h false) (.mk (.askR (largeQarity (a1 - 1)) q2)
      (.askR (smallQarity (a2 - 1)) q1))) u ↔ G0.fband W u := by
    intro u
    rw [hwz, hWe]
    simp only [fband_cons, fband_append]
    tauto
  rw [simple_append_iff] at hsimp
  obtain ⟨hsW, hs0, hW0⟩ := hsimp
  have hmemW : h false ∈ W ∧ h true ∈ W := by rw [hWe]; simp
  -- the image of `h` lies in the face band of `W`, so it misses the ring of `G0`
  have himg : ∀ u ∈ G0.cpring x0', ¬ G0.fband [h false, h true] u := by
    rintro u hu ⟨v, hv, huv⟩
    have hvW : v ∈ W := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [hmemW.1, hmemW.2]
    exact hW0 v hvW ⟨u, hu, cface_symm huv⟩
  refine ⟨fun u hu => hring u hu ?_ (himg u hu), h false, ⟨rfl, ?_, ?_, ?_⟩⟩
  · rintro ⟨⟩ hx
    · exact himg u hu ⟨h false, by simp, hx ▸ G0.cface_refl _⟩
    · exact himg u hu ⟨h true, by simp, hx ▸ G0.cface_refl _⟩
  · simp only [Fitqz, flatqz, flatq, hwz, List.map_cons, List.map_append, List.cons_append]
    unfold Hypermap.Fitq at hq1 hq2
    rw [hqa1, hqa2', ← hq1, ← hq2, ha1, ha2]
  · refine simple_of_fband_iff hsW hWz ?_
    rw [hwz, hWe]
    simp only [List.length_cons, List.length_append]
    omega
  · intro u
    rw [hWz]
    constructor
    · rintro hu ⟨v, hv, huv⟩
      obtain ⟨w, hw, huw⟩ := hu
      exact hW0 w hw ⟨v, hv, cface_trans (cface_symm huw) huv⟩
    · intro hk
      have := (hband u).2 (by
        by_cases hi : NotImage h u
        · exact Or.inl hi
        · refine Or.inr ?_
          simp only [NotImage, not_forall, not_not] at hi
          obtain ⟨b, rfl⟩ := hi
          exact ⟨h b, by cases b <;> simp, G0.cface_refl _⟩)
      rw [fband_append] at this
      exact this.resolve_right hk

/-- The rotation step of Gonthier's `cfquizP`: rotating the ring by `n` rotates the ring
questions back by `n`. -/
private lemma rqsProper_ecpR {G0 G : Hypermap} {x0' : G0.Dart} {x0 : G.Dart} (n : ℕ)
    {h : G.Dart → G0.Dart} {qs : List RingQuestion} (hq : RqsProper x0' (G.ecpR x0 n).pt h qs) :
    RqsProper x0' x0 h (rotr n qs) := by
  obtain ⟨hfit, hring, hsimp, hband⟩ := hq
  rw [cpring_ecpR] at hfit hring hsimp hband
  set r := G.cpring x0
  have hm : qs.length = r.length := by rw [rqsFit_length hfit, length_rot]
  set k := r.length - n with hk
  have hrotr : rotr n qs = qs.drop k ++ qs.take k := by simp [rotr, rot, hm, hk]
  have hka : (qs.take k).length = (r.drop n).length := by simp [hm, hk]
  have hkb : (qs.drop k).length = (r.take n).length := by simp [hm, hk]; omega
  have hqs : qs = qs.take k ++ qs.drop k := (List.take_append_drop k qs).symm
  have hr : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
  rw [rot, hqs, rqsFit_append hka] at hfit
  have hW : rqsWalk G0 qs ((rot n r).map h) = rqsWalk G0 (qs.take k) ((r.drop n).map h) ++
      rqsWalk G0 (qs.drop k) ((r.take n).map h) := by
    rw [rot, List.map_append, hqs, rqsWalk_append G0 (by simpa using hka)]
    simp
  have hW' : rqsWalk G0 (rotr n qs) (r.map h) = rqsWalk G0 (qs.drop k) ((r.take n).map h) ++
      rqsWalk G0 (qs.take k) ((r.drop n).map h) := by
    rw [hrotr]
    conv_lhs => rw [hr, List.map_append]
    rw [rqsWalk_append G0 (by simpa using hkb)]
  have hperm : (rqsWalk G0 qs ((rot n r).map h) ++ G0.cpring x0').Perm
      (rqsWalk G0 (rotr n qs) (r.map h) ++ G0.cpring x0') := by
    rw [hW, hW']
    exact List.perm_append_comm.append_right _
  have hrperm : ((rot n r).map h).Perm (r.map h) := (rot_perm n r).map h
  refine ⟨?_, fun u hu hi hb => hring u hu hi (fun hb' => hb ((fband_of_perm hrperm u).1 hb')),
    (simple_of_perm _ hperm).1 hsimp, fun u => ?_⟩
  · change rqsFit h (rotr n qs) r
    rw [hrotr, hr]
    exact (rqsFit_append hkb).2 ⟨hfit.2, hfit.1⟩
  · rw [← fband_of_perm hperm, hband, fband_of_perm hrperm]

/-! ### Face orbits and arities -/

/-- A predicate preserved by `face` is constant on faces. -/
private lemma iff_of_cface_of_face {G : Hypermap} {Q : G.Dart → Prop}
    (hQ : ∀ u, Q u → Q (G.face u)) {u v : G.Dart} (huv : G.cface u v) : Q u ↔ Q v := by
  have key : ∀ {a b : G.Dart}, G.cface a b → Q a → Q b := by
    intro a b hab ha
    obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 hab
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hQ _ (ih (G.cface_face_iterate a n))
  exact ⟨key huv, key (cface_symm huv)⟩

open Classical in
private lemma arity_eq_card (G : Hypermap) (x : G.Dart) :
    G.arity x = (Finset.univ.filter (G.cface x)).card := by
  have himg : (Finset.range (G.arity x)).image (fun i => G.face^[i] x) =
      Finset.univ.filter (G.cface x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact G.cface_face_iterate x i
    · intro h
      obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 h
      exact ⟨n % G.arity x, Nat.mod_lt _ (G.arity_pos x), Function.iterate_mod_minimalPeriod_eq⟩
  rw [← himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa [arity] using hi)
    (by simpa [arity] using hj) hij

open Classical in
/-- The arity count behind Gonthier's `nFiG`: if `φ` embeds `G` into `G'`, preserving and
reflecting `cface`, every dart of `G'` face-linked to the image and outside the simple list `B`
of new darts is in the image, and the faces of the image meeting `B` are those of the darts in
the face band of `a`, then each face grows by one dart exactly on the face band of `a`. -/
private lemma arity_of_subdiv {G G' : Hypermap} (φ : G.Dart → G'.Dart)
    (hinj : Function.Injective φ) (hcf : ∀ x y, G'.cface (φ x) (φ y) ↔ G.cface x y)
    {B : List G'.Dart} (hB : G'.Simple B) (hBφ : ∀ y, φ y ∉ B)
    (himg : ∀ x u, G'.cface (φ x) u → u ∉ B → ∃ y, φ y = u) {a : List G.Dart}
    (hband : ∀ x, G'.fband B (φ x) ↔ G.fband a x) (x : G.Dart) :
    G'.arity (φ x) = (if G.fband a x then 1 else 0) + G.arity x := by
  rw [arity_eq_card G', arity_eq_card G,
    ← Finset.card_filter_add_card_filter_not (fun u => u ∈ B)]
  congr 1
  · rw [← hband x, ← card_filter_cface_simple hB (φ x)]
    congr 1
    ext u
    simp [and_comm]
  · rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hu, huB⟩
      obtain ⟨y, rfl⟩ := himg x u hu huB
      exact ⟨y, (hcf x y).1 hu, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hcf x y).2 hy, hBφ y⟩

private lemma fband_pair {G : Hypermap} (a b u : G.Dart) :
    G.fband [a, b] u ↔ G.cface u a ∨ G.cface u b := by
  simp [fband]

private lemma fband_triple {G : Hypermap} (a b c u : G.Dart) :
    G.fband [a, b, c] u ↔ G.cface u a ∨ G.cface u b ∨ G.cface u c := by
  simp [fband]

private lemma fband_map_inj_iff {G G' : Hypermap} {φ : G.Dart → G'.Dart}
    (hcf : ∀ x y, G'.cface (φ x) (φ y) ↔ G.cface x y) (l : List G.Dart) (x : G.Dart) :
    G'.fband (l.map φ) (φ x) ↔ G.fband l x := by
  simp only [fband, List.mem_map, exists_exists_and_eq_and, hcf]

private lemma simple_map_iff {G G' : Hypermap} {φ : G.Dart → G'.Dart}
    (hcf : ∀ x y, G'.cface (φ x) (φ y) ↔ G.cface x y) (l : List G.Dart) :
    G'.Simple (l.map φ) ↔ G.Simple l := by
  simp only [Simple, List.pairwise_map, hcf]

/-- `adj x u` holds when `u` is face-linked to the edge of a dart of the face of `x`; for a face
listed by `l`, that is the face band of the edges of `l`. -/
private lemma adj_iff_fband_edges {G : Hypermap} {x : G.Dart} {l : List G.Dart}
    (hl : ∀ z, G.cface x z ↔ z ∈ l) (u : G.Dart) :
    G.adj x u ↔ G.fband (l.map G.edge) u := by
  simp only [adj, rlink, fband, List.mem_map, exists_exists_and_eq_and, hl]
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, cface_symm h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, cface_symm h⟩⟩

/-! ### The `Y` step -/

section StepY

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

private lemma ecpY_pt : (G.ecpY x0).pt = icpX := rfl

private lemma mem_cpring_ecpY {u : (G.ecpY x0).map.Dart} :
    u ∈ (G.ecpY x0).map.cpring (G.ecpY x0).pt ↔
      u = icp icpXe ∨ u = icpX ∨ ∃ y ∈ (G.cpring x0).tail, G.icpY x0 y = u := by
  rw [cpring_ecpY, node_ecpY]
  simp only [List.mem_cons, List.mem_map]

private lemma icpY_mem_cpring_ecpY {y : G.Dart} :
    G.icpY x0 y ∈ (G.ecpY x0).map.cpring (G.ecpY x0).pt ↔ y ∈ (G.cpring x0).tail := by
  rw [mem_cpring_ecpY]
  constructor
  · rintro (h | h | ⟨z, hz, h⟩)
    · cases h
    · cases h
    · rwa [← G.icpY_inj x0 h]
  · exact fun hy => Or.inr (Or.inr ⟨y, hy, rfl⟩)

private lemma cface_ecpY_pt_iff (z : (G.ecpY x0).map.Dart) :
    (G.ecpY x0).map.cface (G.ecpY x0).pt z ↔ z ∈ [icpX, icp icpX] := by
  rw [cface_ecpY, face_ecpY_pt]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

open Classical in
private lemma arity_ecpY_pt : (G.ecpY x0).map.arity (G.ecpY x0).pt = 2 := by
  rw [arity_eq_card, Finset.card_eq_two]
  refine ⟨icpX, icp icpX, nofun, ?_⟩
  ext z
  rw [Finset.mem_filter, cface_ecpY_pt_iff]
  simp

private lemma adj_ecpY_pt_iff (u : (G.ecpY x0).map.Dart) :
    (G.ecpY x0).map.adj (G.ecpY x0).pt u ↔ (G.ecpY x0).map.fband [icpXe, icp icpXe] u :=
  adj_iff_fband_edges cface_ecpY_pt_iff u

open Classical in
/-- The arity of a face of `G` in the `Y` map (Gonthier's `nFiG` in the `Y` case of
`cfquizP`): one more dart on the faces of `node x₀` and `x₀`. -/
private lemma arity_icpY (hpr : G.ProperCpring x0)
    (hnx : ¬ G.cface (G.node x0) x0) (x : G.Dart) :
    (G.ecpY x0).map.arity (G.icpY x0 x) =
      (if G.fband [G.node x0, x0] x then 1 else 0) + G.arity x := by
  have hcf := G.cface_icpY x0
  have hB : ∀ u, (G.ecpY x0).map.fband [icpXe, icp icpXe] u ↔
      (G.ecpY x0).map.fband ([G.node x0, x0].map (G.icpY x0)) u := fun u =>
    (adj_ecpY_pt_iff u).symm.trans (G.adj_ecpY x0 hpr u)
  refine arity_of_subdiv (G.icpY x0) (G.icpY_inj x0) hcf (B := [icpXe, icp icpXe]) ?_ ?_ ?_ ?_ x
  · refine simple_of_fband_iff ?_ hB rfl
    rw [simple_map_iff hcf]
    simpa [Simple] using hnx
  · intro y
    simp [icpY]
  · intro y u hu huB
    rcases u with _ | _ | (_ | _ | z)
    · exact absurd ((cface_ecpY_pt_iff _).1 (cface_symm hu)) (by simp [icpY])
    · simp at huB
    · have h1 : (G.ecpY x0).map.cface (G.ecpY x0).pt (icp icpX) :=
        (cface_ecpY_pt_iff _).2 (by simp)
      exact absurd ((cface_ecpY_pt_iff _).1 (cface_trans h1 (cface_symm hu))) (by simp [icpY])
    · simp at huB
    · exact ⟨z, rfl⟩
  · intro y
    rw [hB, fband_map_inj_iff hcf]

end StepY

private lemma rqsFit_comp {G0 G G' : Hypermap} {h : G'.Dart → G0.Dart} {φ : G.Dart → G'.Dart} :
    ∀ {qs : List RingQuestion} {l : List G.Dart}, (∀ y ∈ l, G'.arity (φ y) = G.arity y) →
      rqsFit h qs (l.map φ) → rqsFit (fun x => h (φ x)) qs l
  | [], [], _, _ => trivial
  | rq :: qs, y :: l, har, hf => by
    simp only [List.map_cons, rqsFit] at hf ⊢
    refine ⟨by rw [hf.1, har y (by simp)], hf.2.1,
      rqsFit_comp (fun z hz => har z (by simp [hz])) hf.2.2⟩
  | [], _ :: _, _, hf => hf.elim
  | _ :: _, [], _, hf => hf.elim

private lemma rqsWalk_map_map {G0 G G' : Hypermap} (h : G'.Dart → G0.Dart) (φ : G.Dart → G'.Dart)
    (qs : List RingQuestion) (l : List G.Dart) :
    rqsWalk G0 qs ((l.map φ).map h) = rqsWalk G0 qs (l.map fun x => h (φ x)) := by
  rw [List.map_map]
  rfl

section StepY2

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

private lemma ecpY_node_v1 :
    (G.ecpY x0).map.node (G.icpY x0 (G.node x0)) = icp icpX := by
  simp [ecpNNode, ecpUNode]

private lemma ecpY_node_icpX : (G.ecpY x0).map.node (icp icpX) = icpXe := by
  simp [ecpNNode]

/-- The core of the `Y` case of Gonthier's `cfquizP`: once the new question `q1'` for the first
ring dart has the same walk faces as the questions of the two darts it replaces, fits, and the
detached face has a good arity when it is not a kernel face, the ring questions stay proper. -/
private lemma rqsProper_ecpY_core {G0 : Hypermap} {x0' : G0.Dart}
    (hpr : G.ProperCpring x0) (hsim : G.Simple (G.cpring x0))
    {h : (G.ecpY x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpY x0).pt h)
    {k1 k2 k3 : Bool} {a1 a2 a3 : ℕ} {q1 q2 q3 : Question} {qs3 : List RingQuestion}
    (hq : RqsProper x0' (G.ecpY x0).pt h (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3))
    (q1' : Question)
    (hWb : ∀ u, G0.fband ((if k1 then [h (G.icpY x0 (G.node x0))] else []) ++
        G0.walkq (G0.node (h (G.icpY x0 (G.node x0)))) q1') u ↔
      G0.fband (((if k1 then [h ((G.ecpY x0).map.node (G.ecpY x0).pt)] else []) ++
        G0.walkq (G0.node (h ((G.ecpY x0).map.node (G.ecpY x0).pt))) q1) ++
        ((if k2 then [h (G.ecpY x0).pt] else []) ++ G0.walkq (G0.node (h (G.ecpY x0).pt)) q2)) u)
    (hWl : ((if k1 then [h (G.icpY x0 (G.node x0))] else []) ++
        G0.walkq (G0.node (h (G.icpY x0 (G.node x0)))) q1').length =
      (((if k1 then [h ((G.ecpY x0).map.node (G.ecpY x0).pt)] else []) ++
        G0.walkq (G0.node (h ((G.ecpY x0).map.node (G.ecpY x0).pt))) q1) ++
        ((if k2 then [h (G.ecpY x0).pt] else []) ++
          G0.walkq (G0.node (h (G.ecpY x0).pt)) q2)).length)
    (hF : G0.Fitq (G0.node (h (G.icpY x0 (G.node x0)))) q1')
    (hR : k2 = false → badRingArity a2 = false) :
    RqsProper x0' x0 (fun x => h (G.icpY x0 x)) (⟨k1, a1 + 1, q1'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3) := by
  obtain ⟨hfit, hring, hsimp, hband⟩ := hq
  have hr : G.cpring x0 = G.node x0 :: x0 :: (G.cpring x0).drop 2 := head_proper_cpring G x0 hpr
  set r1 := (G.cpring x0).drop 2 with hr1def
  have hr' : (G.ecpY x0).map.cpring (G.ecpY x0).pt = (G.ecpY x0).map.node (G.ecpY x0).pt ::
      (G.ecpY x0).pt :: G.icpY x0 x0 :: r1.map (G.icpY x0) := by
    rw [cpring_ecpY]
    conv_lhs => rw [hr]
    rfl
  rw [hr'] at hfit hring hsimp hband
  rw [hr] at hsim
  -- simplicity of the ring of `G`
  have hnx : ¬ G.cface (G.node x0) x0 := by
    have := hsim
    simp only [Simple, List.pairwise_cons] at this
    exact this.1 x0 (by simp)
  have hr1F : ∀ y ∈ r1, ¬ G.fband [G.node x0, x0] y := by
    intro y hy hF'
    rw [fband_pair] at hF'
    simp only [Simple, List.pairwise_cons] at hsim
    rcases hF' with h1 | h1
    · exact hsim.1 y (by simp [hy]) (cface_symm h1)
    · exact hsim.2.1 y hy (cface_symm h1)
  -- arities
  have nFi := arity_icpY hpr hnx
  have har1 : ∀ y ∈ r1, (G.ecpY x0).map.arity (G.icpY x0 y) = G.arity y := by
    intro y hy
    rw [nFi, ite_eq_right (hr1F y hy), zero_add]
  have harv1 : (G.ecpY x0).map.arity (G.icpY x0 (G.node x0)) = 1 + G.arity (G.node x0) := by
    rw [nFi, ite_eq_left ((fband_pair _ _ _).2 (Or.inl (G.cface_refl _)))]
  have harx0 : (G.ecpY x0).map.arity (G.icpY x0 x0) = 1 + G.arity x0 := by
    rw [nFi, ite_eq_left ((fband_pair _ _ _).2 (Or.inr (G.cface_refl _)))]
  have hnu0v1 := G.cface_node_ecpY x0
  have hhnu0 : G0.cface (h ((G.ecpY x0).map.node (G.ecpY x0).pt)) (h (G.icpY x0 (G.node x0))) :=
    (hh.cface _ _).2 hnu0v1
  -- unpack the old fit
  simp only [rqsFit] at hfit
  obtain ⟨Ea1, q1nu0, Ea2, q2u0, Ea3, q3x0, hfit3⟩ := hfit
  rw [arity_ecpY_pt] at Ea2
  rw [arity_of_cface hnu0v1, harv1] at Ea1
  rw [harx0] at Ea3
  -- the walks
  have hWF : ∀ u, G0.fband (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: r1).map fun x => h (G.icpY x0 x)) ++ G0.cpring x0') u ↔
      G0.fband (rqsWalk G0 (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3)
        (List.map h ((G.ecpY x0).map.node (G.ecpY x0).pt :: (G.ecpY x0).pt :: G.icpY x0 x0 ::
          r1.map (G.icpY x0))) ++ G0.cpring x0') u := by
    intro u
    simp only [List.map_cons, rqsWalk, ← rqsWalk_map_map, List.append_assoc]
    simp only [← List.append_assoc] at hWb ⊢
    simp only [fband_append] at hWb ⊢
    rw [hWb]
  have hWL : (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: r1).map fun x => h (G.icpY x0 x)) ++ G0.cpring x0').length =
      (rqsWalk G0 (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3)
        (List.map h ((G.ecpY x0).map.node (G.ecpY x0).pt :: (G.ecpY x0).pt :: G.icpY x0 x0 ::
          r1.map (G.icpY x0))) ++ G0.cpring x0').length := by
    simp only [List.map_cons, rqsWalk, ← rqsWalk_map_map, List.length_append] at hWl ⊢
    omega
  -- the face band of the ring
  set F1 : G0.Dart → Prop :=
    G0.fband ((G.node x0 :: x0 :: r1).map fun x => h (G.icpY x0 x)) with hF1
  have hErY : ∀ u, G0.fband (List.map h ((G.ecpY x0).map.node (G.ecpY x0).pt ::
      (G.ecpY x0).pt :: G.icpY x0 x0 :: r1.map (G.icpY x0))) u ↔
        G0.cface u (h (G.ecpY x0).pt) ∨ F1 u := by
    intro u
    simp only [hF1, List.map_cons, fband_cons, List.map_map]
    have : G0.cface u (h ((G.ecpY x0).map.node (G.ecpY x0).pt)) ↔
        G0.cface u (h (G.icpY x0 (G.node x0))) :=
      ⟨fun h' => cface_trans h' hhnu0, fun h' => cface_trans h' (cface_symm hhnu0)⟩
    rw [this]
    simp only [Function.comp_def]
    tauto
  -- the darts outside the ring of `G` commute with `node`
  have hnode : ∀ x, x ∉ G.node x0 :: x0 :: r1 →
      h ((G.ecpY x0).map.node (G.icpY x0 x)) = G0.node (h (G.icpY x0 x)) := by
    intro x hx
    apply hh.node
    rw [icpY_mem_cpring_ecpY, hr, List.tail_cons]
    exact fun hm => hx (List.mem_cons_of_mem _ hm)
  have hQ : ∀ u, (NotImage (fun x => h (G.icpY x0 x)) u ∨ F1 u) →
      (NotImage (fun x => h (G.icpY x0 x)) (G0.face u) ∨ F1 (G0.face u)) := by
    intro u
    contrapose!
    rintro ⟨hi, hF⟩
    simp only [NotImage, not_forall, not_not] at hi
    obtain ⟨x, hx⟩ := hi
    have hxr : x ∉ G.node x0 :: x0 :: r1 := by
      intro hm
      apply hF
      rw [← hx]
      exact ⟨_, List.mem_map_of_mem hm, G0.cface_refl _⟩
    have hx1 : x ≠ G.node x0 := fun e => hxr (by simp [e])
    have hx2 : x ≠ x0 := fun e => hxr (by simp [e])
    refine ⟨fun hn => hn (G.edge (G.node x)) ?_, fun hF' => hF ((fband_face _ _).2 hF')⟩
    show h (G.icpY x0 (G.edge (G.node x))) = u
    rw [← icpY_edge, ← icpY_node G x0 hx1 hx2, hh.edge, hnode x hxr, hx, G0.edge_node_face]
  have hQc : ∀ {u v}, G0.cface u v → ((NotImage (fun x => h (G.icpY x0 x)) u ∨ F1 u) ↔
      (NotImage (fun x => h (G.icpY x0 x)) v ∨ F1 v)) :=
    fun huv => iff_of_cface_of_face hQ huv
  have hband' : ∀ u, G0.fband (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: r1).map fun x => h (G.icpY x0 x)) ++ G0.cpring x0') u ↔
      NotImage (fun x => h (G.icpY x0 x)) u ∨ F1 u := by
    intro u
    rw [hWF, hband, hErY]
    by_cases hi : NotImage h u
    · have : NotImage (fun x => h (G.icpY x0 x)) u := fun x => hi _
      tauto
    · simp only [NotImage, not_forall, not_not] at hi
      obtain ⟨w, rfl⟩ := hi
      have hni : ¬ NotImage h (h w) := fun hn => hn w rfl
      rcases G.fband_icpY x0 w with ⟨x, hwx⟩ | hpw
      · have hcu : G0.cface (h w) (h (G.icpY x0 x)) := (hh.cface _ _).2 hwx
        have hnc : ¬ G0.cface (h w) (h (G.ecpY x0).pt) := by
          rw [hh.cface]
          exact fun hc => not_cface_ecpY_pt_icpY _ _ x (cface_trans (cface_symm hc) hwx)
        rw [hQc hcu]
        have hni' : ¬ NotImage (fun x => h (G.icpY x0 x)) (h (G.icpY x0 x)) :=
          fun hn => hn x rfl
        have : F1 (h w) ↔ F1 (h (G.icpY x0 x)) := fband_of_cface hcu
        tauto
      · have hcu : G0.cface (h w) (h (G.ecpY x0).pt) := (hh.cface _ _).2 (cface_symm hpw)
        have hni' : NotImage (fun x => h (G.icpY x0 x)) (h w) := by
          intro y hy
          have := hh.inj hy
          exact not_cface_ecpY_pt_icpY _ _ y (this ▸ hpw)
        tauto
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hr]
  rotate_left 2
  · exact simple_of_fband_iff hsimp hWF hWL
  · exact hband'
  · simp only [rqsFit]
    refine ⟨?_, hF, ?_, q3x0, rqsFit_comp har1 hfit3⟩
    · rw [← arity_of_cface hhnu0, Ea1]
      omega
    · rw [Ea3]
      omega
  · intro u hu hni hnF
    by_cases hc : G0.cface (h (G.ecpY x0).pt) u
    · cases hk2 : k2
      · have hb := hR hk2
        apply goodRingArity_of_badRingArity
        rw [← arity_of_cface hc, Ea2]
        simpa using hb
      · exfalso
        rw [simple_append_iff] at hsimp
        refine hsimp.2.2 (h (G.ecpY x0).pt) ?_ ⟨u, hu, hc⟩
        simp only [List.map_cons, rqsWalk, hk2, ite_true, List.mem_append, List.mem_cons]
        tauto
    · refine hring u hu ?_ ?_
      · have h1 := (hband' u).2 (Or.inl hni)
        rw [hWF, hband, hErY] at h1
        rcases h1 with h1 | h1 | h1
        · exact h1
        · exact absurd (cface_symm h1) hc
        · exact absurd h1 hnF
      · rw [hErY]
        rintro (h1 | h1)
        · exact hc (cface_symm h1)
        · exact hnF h1

end StepY2

private lemma fband_ite_cface {G : Hypermap} {a b : G.Dart} (hab : G.cface a b) (k : Bool)
    (u : G.Dart) : G.fband (if k then [a] else []) u ↔ G.fband (if k then [b] else []) u := by
  cases k
  · simp
  · simp only [ite_true]
    simp only [fband, List.mem_singleton, exists_eq_left]
    exact ⟨fun h => cface_trans h hab, fun h => cface_trans h (cface_symm hab)⟩

private lemma arity_edge_node {G : Hypermap} (x : G.Dart) :
    G.arity (G.edge (G.node x)) = G.arity x := by
  rw [← G.arity_face, G.face_edge_node]

private lemma cface_edge_node {G : Hypermap} (x : G.Dart) : G.cface (G.edge (G.node x)) x := by
  have := G.cface_face (G.edge (G.node x))
  rwa [G.face_edge_node] at this

private lemma cfquizY_true (rq1 : RingQuestion) (a2 : ℕ) (q2 : Question)
    (rqs' : Question → List RingQuestion) (hb : badSmallArity (smallQarity a2) = false) :
    ∃ q1', cfquizY rq1 ⟨true, a2, q2⟩ rqs' = rqs' q1' ∧
      (∀ (G0 : Hypermap) (y : G0.Dart), G0.walkq y q1' =
        y :: (G0.walkq (G0.qstepL y) q2 ++ G0.walkq (G0.qstepR y) rq1.question)) ∧
      flatq q1' = (smallQarity a2).toNat :: (flatq q2 ++ flatq rq1.question) := by
  obtain ⟨k1, a1, q1⟩ := rq1
  cases q1 <;> cases q2 <;> simp only [cfquizY, hb, ite_true, Bool.false_eq_true, ite_false] <;>
    exact ⟨_, rfl, fun G0 y => by simp [walkq], by simp [flatq]⟩

private lemma fband_nil_iff {G : Hypermap} (u : G.Dart) : G.fband [] u ↔ False := by
  simp [fband]

section StepY3

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

/-- The `Y` case of Gonthier's `cfquizP`: the ring questions computed by `cfquizY` are proper
for the map before the `Y` step. -/
private lemma rqsProper_ecpY {G0 : Hypermap} {x0' : G0.Dart}
    (hpr : G.ProperCpring x0) (hsim : G.Simple (G.cpring x0))
    {h : (G.ecpY x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpY x0).pt h)
    {rq1 rq2 rq3 : RingQuestion} {qs3 : List RingQuestion}
    (hq : RqsProper x0' (G.ecpY x0).pt h (rq1 :: rq2 :: rq3 :: qs3))
    (hne : cfquizY rq1 rq2 (rqsY rq1 rq3 qs3) ≠ []) :
    RqsProper x0' x0 (fun x => h (G.icpY x0 x)) (cfquizY rq1 rq2 (rqsY rq1 rq3 qs3)) := by
  obtain ⟨k1, a1, q1⟩ := rq1
  obtain ⟨k2, a2, q2⟩ := rq2
  obtain ⟨k3, a3, q3⟩ := rq3
  have hr : G.cpring x0 = G.node x0 :: x0 :: (G.cpring x0).drop 2 := head_proper_cpring G x0 hpr
  have htail : (G.cpring x0).tail = x0 :: (G.cpring x0).drop 2 := by
    conv_lhs => rw [hr]
    rfl
  have hr' : (G.ecpY x0).map.cpring (G.ecpY x0).pt = (G.ecpY x0).map.node (G.ecpY x0).pt ::
      (G.ecpY x0).pt :: G.icpY x0 x0 :: ((G.cpring x0).drop 2).map (G.icpY x0) := by
    rw [cpring_ecpY, htail]
    rfl
  have hfit := hq.fit
  rw [hr'] at hfit
  obtain ⟨-, q1nu0, Ea2, q2u0, -⟩ := hfit
  rw [arity_ecpY_pt] at Ea2
  -- the darts around the new face
  have hnd : G.node x0 ∉ x0 :: (G.cpring x0).drop 2 := by
    have := G.cpring_uniq x0
    rw [hr] at this
    exact (List.nodup_cons.1 this).1
  have hv1 : G.icpY x0 (G.node x0) ∉ (G.ecpY x0).map.cpring (G.ecpY x0).pt := by
    rw [icpY_mem_cpring_ecpY, htail]
    exact hnd
  have hiX : (icp icpX : (G.ecpY x0).map.Dart) ∉ (G.ecpY x0).map.cpring (G.ecpY x0).pt := by
    rw [mem_cpring_ecpY]
    rintro (h1 | h1 | ⟨y, -, h1⟩) <;> cases h1
  have hn1 : G0.node (h (G.icpY x0 (G.node x0))) = h (icp icpX) := by
    rw [← hh.node _ hv1, ecpY_node_v1]
  have en_v1 : G0.edge (G0.node (h (G.icpY x0 (G.node x0)))) =
      h ((G.ecpY x0).map.node (G.ecpY x0).pt) := by
    rw [hn1, ← hh.edge, node_ecpY]
    rfl
  have enn_v1 : G0.edge (G0.node (G0.node (h (G.icpY x0 (G.node x0))))) = h (G.ecpY x0).pt := by
    rw [hn1, ← hh.node _ hiX, ecpY_node_icpX, ← hh.edge]
    rfl
  have hcu : G0.cface (h (G.ecpY x0).pt) (G0.node (h (G.icpY x0 (G.node x0)))) := by
    have := cface_edge_node (G0.node (h (G.icpY x0 (G.node x0))))
    rwa [enn_v1] at this
  have hcv : G0.cface (h ((G.ecpY x0).map.node (G.ecpY x0).pt)) (h (G.icpY x0 (G.node x0))) :=
    (hh.cface _ _).2 (G.cface_node_ecpY x0)
  have hk1 := fband_ite_cface (cface_symm hcv) k1
  have hqL : G0.qstepL (G0.node (h (G.icpY x0 (G.node x0)))) = G0.node (h (G.ecpY x0).pt) := by
    rw [qstepL, enn_v1]
  have hqR : G0.qstepR (G0.node (h (G.icpY x0 (G.node x0)))) =
      G0.node (h ((G.ecpY x0).map.node (G.ecpY x0).pt)) := by
    rw [qstepR, en_v1]
  have core := rqsProper_ecpY_core hpr hsim hh hq
  cases k2
  · -- the detached face is not a kernel face
    by_cases hb : badRingArity a2 = true
    · simp [cfquizY, hb] at hne
    simp only [Bool.not_eq_true] at hb
    have hR : false = false → badRingArity a2 = false := fun _ => hb
    rcases q1 with _ | ⟨qa⟩ | ⟨qa, q⟩ | ⟨qa, q⟩ | ⟨qa, q, q'⟩ | ⟨qa, q⟩ | ⟨qa, q⟩ <;>
      rcases q2 with _ | ⟨qb⟩ | ⟨qb, p⟩ | ⟨qb, p⟩ | ⟨qb, p, p'⟩ | ⟨qb, p⟩ | ⟨qb, p⟩ <;>
      simp only [cfquizY, hb, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false] at hne ⊢
    · -- `ask0`, `ask0`
      refine core .ask0 (fun u => ?_) ?_ (by simp [Fitq, walkq, flatq]) hR
      · simp only [walkq, List.append_nil, Bool.false_eq_true, ite_false]
        exact hk1 u
      · cases k1 <;> simp [walkq]
    · -- `ask0`, `askL`
      have hw : G0.walkq (G0.node (h (G.icpY x0 (G.node x0)))) (.askLL qb p) =
          G0.edge (G0.node (G0.node (h (G.ecpY x0).pt))) ::
            G0.walkq (G0.qstepL (G0.node (h (G.ecpY x0).pt))) p := by
        simp only [walkq, hqL]
      have hce := cface_edge_node (G0.node (h (G.ecpY x0).pt))
      refine core (.askLL qb p) (fun u => ?_) ?_ ?_ hR
      · rw [hw]
        simp only [walkq, List.append_nil, Bool.false_eq_true, ite_false, List.nil_append,
          fband_append, fband_cons, hk1 u]
        have e1 : G0.cface u (G0.edge (G0.node (G0.node (h (G.ecpY x0).pt)))) ↔
            G0.cface u (G0.node (h (G.ecpY x0).pt)) :=
          ⟨fun h1 => cface_trans h1 hce, fun h1 => cface_trans h1 (cface_symm hce)⟩
        rw [e1]
      · rw [hw]
        cases k1 <;> simp [walkq]
      · unfold Fitq at q2u0 ⊢
        rw [hw]
        simp only [flatq, walkq, List.map_cons] at q2u0 ⊢
        rw [q2u0, arity_edge_node]
    · -- `askR`, `ask0`
      have hw : G0.walkq (G0.node (h (G.icpY x0 (G.node x0)))) (.askRR qa q) =
          G0.walkq (G0.node (h ((G.ecpY x0).map.node (G.ecpY x0).pt))) (.askR qa q) := by
        simp only [walkq, hqR]
      refine core (.askRR qa q) (fun u => ?_) ?_ ?_ hR
      · rw [hw]
        simp only [Bool.false_eq_true, ite_false, fband_append, hk1 u]
        simp only [walkq, fband_nil_iff, or_false]
      · rw [hw]
        cases k1 <;> simp [walkq]
      · unfold Fitq at q1nu0 ⊢
        rw [hw]
        simpa [flatq] using q1nu0
  · -- the detached face is a kernel face
    by_cases hb : badSmallArity (smallQarity a2) = true
    · simp [cfquizY, hb] at hne
    simp only [Bool.not_eq_true] at hb
    obtain ⟨q1', hc, hw, hf⟩ := cfquizY_true ⟨k1, a1, q1⟩ a2 q2
      (rqsY ⟨k1, a1, q1⟩ ⟨k3, a3, q3⟩ qs3) hb
    have hwq := hw G0 (G0.node (h (G.icpY x0 (G.node x0))))
    rw [hqL, hqR] at hwq
    rw [hc]
    refine core q1' (fun u => ?_) ?_ ?_ (by nofun)
    · rw [hwq]
      simp only [fband_append, fband_cons, hk1 u, ite_true]
      have e1 : G0.cface u (G0.node (h (G.icpY x0 (G.node x0)))) ↔ G0.cface u (h (G.ecpY x0).pt) :=
        ⟨fun h1 => cface_trans h1 (cface_symm hcu), fun h1 => cface_trans h1 hcu⟩
      simp only [fband_nil_iff, or_false]
      tauto
    · rw [hwq]
      cases k1 <;> simp <;> omega
    · unfold Fitq at q1nu0 q2u0 ⊢
      rw [hwq, hf, List.map_cons, List.map_append, ← q1nu0, ← q2u0,
        ← arity_of_cface hcu, Ea2, smallQarity_toNat hb]

end StepY3

/-- A dart whose face lies in the image of `h` keeps its arity. -/
private lemma arity_comp_of_image {G0 G : Hypermap} {h : G.Dart → G0.Dart}
    (hinj : Function.Injective h) (hcf : ∀ x y, G0.cface (h x) (h y) ↔ G.cface x y)
    {x : G.Dart} (himg : ∀ u, G0.cface (h x) u → ∃ w, h w = u) : G0.arity (h x) = G.arity x := by
  classical
  rw [arity_eq_card, arity_eq_card, ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hu
    obtain ⟨w, rfl⟩ := himg u hu
    exact ⟨w, (hcf x w).1 hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (hcf x w).2 hw

/-! ### The `H` step -/

section StepH

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

private lemma ecpH_pt : (G.ecpH x0).pt = icpX := rfl

private lemma ecpH_node_pt (hp : G.ProperCpring x0) :
    (G.ecpH x0).map.node (G.ecpH x0).pt = icp (icp icpXe) := by
  rw [node_ecpH G x0 hp, node_ecpY]

private lemma ecpH_node_v1 (hp : G.ProperCpring x0) :
    (G.ecpH x0).map.node (G.icpH x0 (G.node x0)) = icp (icp icpX) := by
  have hp' : x0 ≠ G.node x0 := hp
  simp [ecpNNode, ecpUNode]

private lemma ecpH_node_v2 (hp : G.ProperCpring x0) :
    (G.ecpH x0).map.node (G.icpH x0 x0) = icp icpX := by
  have hp' : x0 ≠ G.node x0 := hp
  simp [ecpNNode, ecpUNode, ecpUFace, ecpEdge, LongCpring, hp']

private lemma ecpH_node_icpX (hp : G.ProperCpring x0) :
    (G.ecpH x0).map.node (icp icpX) = icpXe := by
  have hp' : x0 ≠ G.node x0 := hp
  simp [ecpNNode]

private lemma mem_cpring_ecpH (hp : G.ProperCpring x0) {u : (G.ecpH x0).map.Dart} :
    u ∈ (G.ecpH x0).map.cpring (G.ecpH x0).pt ↔
      u = icp (icp icpXe) ∨ u = icpX ∨ ∃ y ∈ (G.cpring x0).drop 2, G.icpH x0 y = u := by
  rw [cpring_ecpH G x0 hp, ecpH_node_pt hp]
  simp only [List.mem_cons, List.mem_map]

private lemma icpH_mem_cpring_ecpH (hp : G.ProperCpring x0) {y : G.Dart} :
    G.icpH x0 y ∈ (G.ecpH x0).map.cpring (G.ecpH x0).pt ↔ y ∈ (G.cpring x0).drop 2 := by
  rw [mem_cpring_ecpH hp]
  constructor
  · rintro (h | h | ⟨z, hz, h⟩)
    · cases h
    · cases h
    · rwa [← G.icpH_inj x0 h]
  · exact fun hy => Or.inr (Or.inr ⟨y, hy, rfl⟩)

private lemma cface_ecpH_pt_iff (hp : G.ProperCpring x0) (z : (G.ecpH x0).map.Dart) :
    (G.ecpH x0).map.cface (G.ecpH x0).pt z ↔ z ∈ [icpX, icp icpX, icp (icp icpX)] := by
  rw [cface_ecpH G x0 hp, face_face_ecpH_pt G x0 hp, face_ecpH_pt]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

open Classical in
private lemma arity_ecpH_pt (hp : G.ProperCpring x0) :
    (G.ecpH x0).map.arity (G.ecpH x0).pt = 3 := by
  rw [arity_eq_card, Finset.card_eq_three]
  refine ⟨icpX, icp icpX, icp (icp icpX), nofun, nofun, nofun, ?_⟩
  ext z
  rw [Finset.mem_filter, cface_ecpH_pt_iff hp]
  simp

private lemma adj_ecpH_pt_iff (hp : G.ProperCpring x0) (u : (G.ecpH x0).map.Dart) :
    (G.ecpH x0).map.adj (G.ecpH x0).pt u ↔
      (G.ecpH x0).map.fband [icpXe, icp icpXe, icp (icp icpXe)] u :=
  adj_iff_fband_edges (cface_ecpH_pt_iff hp) u

open Classical in
/-- The arity of a face of `G` in the `H` map (Gonthier's `nFiG` in the `H` case of
`cfquizP`): one more dart on the faces of `node x₀`, `x₀` and `face (edge x₀)`. -/
private lemma arity_icpH (hpr : G.ProperCpring x0)
    (hs : G.Simple [G.node x0, x0, G.face (G.edge x0)]) (x : G.Dart) :
    (G.ecpH x0).map.arity (G.icpH x0 x) =
      (if G.fband [G.node x0, x0, G.face (G.edge x0)] x then 1 else 0) + G.arity x := by
  have hcf := G.cface_icpH x0
  have hB : ∀ u, (G.ecpH x0).map.fband [icpXe, icp icpXe, icp (icp icpXe)] u ↔
      (G.ecpH x0).map.fband ([G.node x0, x0, G.face (G.edge x0)].map (G.icpH x0)) u :=
    fun u => (adj_ecpH_pt_iff hpr u).symm.trans (G.adj_ecpH x0 hpr u)
  refine arity_of_subdiv (G.icpH x0) (G.icpH_inj x0) hcf
    (B := [icpXe, icp icpXe, icp (icp icpXe)]) ?_ ?_ ?_ ?_ x
  · refine simple_of_fband_iff ?_ hB rfl
    rwa [simple_map_iff hcf]
  · intro y
    simp [icpH]
  · intro y u hu huB
    have hno : ∀ z, (G.ecpH x0).map.cface (G.ecpH x0).pt z →
        ¬ (G.ecpH x0).map.cface (G.icpH x0 y) z := fun z hz hyz =>
      not_cface_ecpH_pt_icpH _ _ hpr y (cface_trans hz (cface_symm hyz))
    rcases u with _ | _ | (_ | _ | (_ | _ | z))
    · exact absurd hu (hno _ ((cface_ecpH_pt_iff hpr _).2 (by simp)))
    · simp at huB
    · exact absurd hu (hno _ ((cface_ecpH_pt_iff hpr _).2 (by simp)))
    · simp at huB
    · exact absurd hu (hno _ ((cface_ecpH_pt_iff hpr _).2 (by simp)))
    · simp at huB
    · exact ⟨z, rfl⟩
  · intro y
    rw [hB, fband_map_inj_iff hcf]

end StepH

section StepH2

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

/-- The core of the `H` case of Gonthier's `cfquizP`: once the new questions `q1'` (first ring
dart) and `q2'` (the new kernel dart `icpH x₀`) have the walk faces of the two questions they
replace plus the face of `icpH x₀`, and fit, and the detached face has a good arity when it is
not a kernel face, the ring questions stay proper. -/
private lemma rqsProper_ecpH_core {G0 : Hypermap} {x0' : G0.Dart}
    (hpr : G.ProperCpring x0) (hlong : G.LongCpring x0) (hsim : G.Simple (G.cpring x0))
    {h : (G.ecpH x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpH x0).pt h)
    {k1 k2 k3 : Bool} {a1 a2 a3 : ℕ} {q1 q2 q3 : Question} {qs3 : List RingQuestion}
    (hq : RqsProper x0' (G.ecpH x0).pt h (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3))
    (q1' q2' : Question)
    (hWb : ∀ u, G0.fband (((if k1 then [h (G.icpH x0 (G.node x0))] else []) ++
        G0.walkq (G0.node (h (G.icpH x0 (G.node x0)))) q1') ++
        ([h (G.icpH x0 x0)] ++ G0.walkq (G0.node (h (G.icpH x0 x0))) q2')) u ↔
      G0.fband (h (G.icpH x0 x0) :: (((if k1 then [h ((G.ecpH x0).map.node (G.ecpH x0).pt)]
        else []) ++ G0.walkq (G0.node (h ((G.ecpH x0).map.node (G.ecpH x0).pt))) q1) ++
        ((if k2 then [h (G.ecpH x0).pt] else []) ++ G0.walkq (G0.node (h (G.ecpH x0).pt)) q2))) u)
    (hWl : (((if k1 then [h (G.icpH x0 (G.node x0))] else []) ++
        G0.walkq (G0.node (h (G.icpH x0 (G.node x0)))) q1') ++
        ([h (G.icpH x0 x0)] ++ G0.walkq (G0.node (h (G.icpH x0 x0))) q2')).length =
      (((if k1 then [h ((G.ecpH x0).map.node (G.ecpH x0).pt)] else []) ++
        G0.walkq (G0.node (h ((G.ecpH x0).map.node (G.ecpH x0).pt))) q1) ++
        ((if k2 then [h (G.ecpH x0).pt] else []) ++
          G0.walkq (G0.node (h (G.ecpH x0).pt)) q2)).length + 1)
    (hF1 : G0.Fitq (G0.node (h (G.icpH x0 (G.node x0)))) q1')
    (hF2 : G0.Fitq (G0.node (h (G.icpH x0 x0))) q2')
    (hR : k2 = false → badRingArity (a2 + 1) = false) :
    RqsProper x0' x0 (fun x => h (G.icpH x0 x))
      (⟨k1, a1 + 1, q1'⟩ :: ⟨true, 1, q2'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3) := by
  obtain ⟨hfit, hring, hsimp, hband⟩ := hq
  have hr : G.cpring x0 =
      G.node x0 :: x0 :: G.face (G.edge x0) :: (G.cpring x0).drop 3 :=
    head_long_cpring G x0 hlong
  set r1 := (G.cpring x0).drop 3 with hr1def
  have hd2 : (G.cpring x0).drop 2 = G.face (G.edge x0) :: r1 := by
    conv_lhs => rw [hr]
    rfl
  have hr' : (G.ecpH x0).map.cpring (G.ecpH x0).pt = (G.ecpH x0).map.node (G.ecpH x0).pt ::
      (G.ecpH x0).pt :: G.icpH x0 (G.face (G.edge x0)) :: r1.map (G.icpH x0) := by
    rw [cpring_ecpH G x0 hpr, hd2]
    rfl
  rw [hr'] at hfit hring hsimp hband
  rw [hr] at hsim
  set fe := G.face (G.edge x0) with hfe
  -- simplicity of the ring of `G`
  have hs3 : G.Simple [G.node x0, x0, fe] := by
    simp only [Simple, List.pairwise_cons] at hsim ⊢
    refine ⟨fun y hy => hsim.1 y (by simp at hy ⊢; tauto), fun y hy => hsim.2.1 y (by
      simp at hy ⊢; tauto), fun y hy => hsim.2.2.1 y (by simp at hy), List.Pairwise.nil⟩
  have hr1F : ∀ y ∈ r1, ¬ G.fband [G.node x0, x0, fe] y := by
    intro y hy hF'
    rw [fband_triple] at hF'
    simp only [Simple, List.pairwise_cons] at hsim
    rcases hF' with h1 | h1 | h1
    · exact hsim.1 y (by simp [hy]) (cface_symm h1)
    · exact hsim.2.1 y (by simp [hy]) (cface_symm h1)
    · exact hsim.2.2.1 y hy (cface_symm h1)
  -- arities
  have nFi := arity_icpH hpr hs3
  have har1 : ∀ y ∈ r1, (G.ecpH x0).map.arity (G.icpH x0 y) = G.arity y := by
    intro y hy
    rw [nFi, ite_eq_right (hr1F y hy), zero_add]
  have harv1 : (G.ecpH x0).map.arity (G.icpH x0 (G.node x0)) = 1 + G.arity (G.node x0) := by
    rw [nFi, ite_eq_left ((fband_triple _ _ _ _).2 (Or.inl (G.cface_refl _)))]
  have harv2 : (G.ecpH x0).map.arity (G.icpH x0 x0) = 1 + G.arity x0 := by
    rw [nFi, ite_eq_left ((fband_triple _ _ _ _).2 (Or.inr (Or.inl (G.cface_refl _))))]
  have harv3 : (G.ecpH x0).map.arity (G.icpH x0 fe) = 1 + G.arity fe := by
    rw [nFi, ite_eq_left ((fband_triple _ _ _ _).2 (Or.inr (Or.inr (G.cface_refl _))))]
  have hnu0v1 := G.cface_node_ecpH x0 hpr
  have hhnu0 : G0.cface (h ((G.ecpH x0).map.node (G.ecpH x0).pt)) (h (G.icpH x0 (G.node x0))) :=
    (hh.cface _ _).2 hnu0v1
  -- unpack the old fit
  obtain ⟨Ea1, q1nu0, Ea2, q2u0, Ea3, q3v3, hfit3⟩ := hfit
  dsimp only at Ea1 Ea2 Ea3
  rw [arity_ecpH_pt hpr] at Ea2
  rw [arity_of_cface hnu0v1, harv1] at Ea1
  rw [harv3] at Ea3
  -- the face of `icpH x₀` misses the old walk, the ring and the image of the ring
  have hcfv2 : ∀ y, (G.ecpH x0).map.cface (G.icpH x0 x0) (G.icpH x0 y) ↔ G.cface x0 y :=
    G.cface_icpH x0 x0
  have hrHv2 : ¬ G0.fband (List.map h ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt ::
      G.icpH x0 fe :: r1.map (G.icpH x0))) (h (G.icpH x0 x0)) := by
    simp only [List.map_cons, fband_cons, List.map_map, hh.cface, not_or]
    simp only [Simple, List.pairwise_cons] at hsim
    refine ⟨fun h1 => hsim.1 x0 (by simp) (cface_symm ((hcfv2 _).1
      (cface_trans h1 hnu0v1))), fun h1 => not_cface_ecpH_pt_icpH _ _ hpr x0 (cface_symm h1),
      fun h1 => hsim.2.1 fe (by simp) ((hcfv2 _).1 h1), ?_⟩
    rintro ⟨_, hy, h1⟩
    simp only [List.mem_map, Function.comp_apply] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact hsim.2.1 y (by simp [hy]) ((hcfv2 _).1 ((hh.cface _ _).1 h1))
  have hpHv2 : ¬ G0.fband (rqsWalk G0 (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3)
      (List.map h ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt ::
        G.icpH x0 fe :: r1.map (G.icpH x0))) ++ G0.cpring x0') (h (G.icpH x0 x0)) := by
    rw [hband]
    rintro (h1 | h1)
    · exact h1 _ rfl
    · exact hrHv2 h1
  have harv2' : G0.arity (h (G.icpH x0 x0)) = 1 + G.arity x0 := by
    rw [arity_comp_of_image hh.inj hh.cface (fun u hu => ?_), harv2]
    by_contra hni
    exact hpHv2 ((fband_of_cface hu).2 ((hband u).2 (Or.inl (fun w hw => hni ⟨w, hw⟩))))
  -- the walks
  have hWF : ∀ u, G0.fband (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨true, 1, q2'⟩ ::
      ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: fe :: r1).map fun x => h (G.icpH x0 x)) ++ G0.cpring x0') u ↔
      G0.fband (h (G.icpH x0 x0) :: (rqsWalk G0 (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ ::
        ⟨k3, a3, q3⟩ :: qs3)
        (List.map h ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt ::
          G.icpH x0 fe :: r1.map (G.icpH x0))) ++ G0.cpring x0')) u := by
    intro u
    simp only [List.map_cons, rqsWalk, ← rqsWalk_map_map, List.append_assoc, ite_true,
      List.cons_append, List.nil_append] at hWb ⊢
    simp only [← List.append_assoc, ← List.cons_append] at hWb ⊢
    simp only [fband_append] at hWb ⊢
    rw [hWb]
  have hWL : (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨true, 1, q2'⟩ :: ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: fe :: r1).map fun x => h (G.icpH x0 x)) ++ G0.cpring x0').length =
      (h (G.icpH x0 x0) :: (rqsWalk G0 (⟨k1, a1, q1⟩ :: ⟨k2, a2, q2⟩ :: ⟨k3, a3, q3⟩ :: qs3)
        (List.map h ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt ::
          G.icpH x0 fe :: r1.map (G.icpH x0))) ++ G0.cpring x0')).length := by
    simp only [List.map_cons, rqsWalk, ← rqsWalk_map_map, List.length_append, List.length_cons,
      ite_true] at hWl ⊢
    omega
  have hsimp' := (simple_cons _ _).2 ⟨hpHv2, hsimp⟩
  -- the face band of the ring
  set F1 : G0.Dart → Prop :=
    G0.fband ((G.node x0 :: x0 :: fe :: r1).map fun x => h (G.icpH x0 x)) with hF1def
  have hErH : ∀ u, G0.cface u (h (G.icpH x0 x0)) ∨ G0.fband (List.map h
      ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt :: G.icpH x0 fe ::
        r1.map (G.icpH x0))) u ↔ G0.cface u (h (G.ecpH x0).pt) ∨ F1 u := by
    intro u
    simp only [hF1def, List.map_cons, fband_cons, List.map_map]
    have : G0.cface u (h ((G.ecpH x0).map.node (G.ecpH x0).pt)) ↔
        G0.cface u (h (G.icpH x0 (G.node x0))) :=
      ⟨fun h' => cface_trans h' hhnu0, fun h' => cface_trans h' (cface_symm hhnu0)⟩
    rw [this]
    simp only [Function.comp_def]
    constructor <;> intro hx <;> rcases hx with hx | hx | hx | hx | hx <;>
      simp only [hx, true_or, or_true]
  -- the darts outside the ring of `G` commute with `node`
  have hnode : ∀ x, x ∉ G.node x0 :: x0 :: fe :: r1 →
      h ((G.ecpH x0).map.node (G.icpH x0 x)) = G0.node (h (G.icpH x0 x)) := by
    intro x hx
    apply hh.node
    rw [icpH_mem_cpring_ecpH hpr, hd2]
    exact fun hm => hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hQ : ∀ u, (NotImage (fun x => h (G.icpH x0 x)) u ∨ F1 u) →
      (NotImage (fun x => h (G.icpH x0 x)) (G0.face u) ∨ F1 (G0.face u)) := by
    intro u
    contrapose!
    rintro ⟨hi, hF⟩
    simp only [NotImage, not_forall, not_not] at hi
    obtain ⟨x, hx⟩ := hi
    have hxr : x ∉ G.node x0 :: x0 :: fe :: r1 := by
      intro hm
      apply hF
      rw [← hx]
      exact ⟨_, List.mem_map_of_mem hm, G0.cface_refl _⟩
    have hx1 : x ≠ G.node x0 := fun e => hxr (by simp [e])
    have hx2 : x ≠ x0 := fun e => hxr (by simp [e])
    have hx3 : x ≠ fe := fun e => hxr (by simp [e])
    refine ⟨fun hn => hn (G.edge (G.node x)) ?_, fun hF' => hF ((fband_face _ _).2 hF')⟩
    show h (G.icpH x0 (G.edge (G.node x))) = u
    rw [← icpH_edge, ← icpH_node G x0 hx1 hx2 hx3, hh.edge, hnode x hxr, hx,
      G0.edge_node_face]
  have hQc : ∀ {u v}, G0.cface u v → ((NotImage (fun x => h (G.icpH x0 x)) u ∨ F1 u) ↔
      (NotImage (fun x => h (G.icpH x0 x)) v ∨ F1 v)) :=
    fun huv => iff_of_cface_of_face hQ huv
  have hband' : ∀ u, G0.fband (rqsWalk G0 (⟨k1, a1 + 1, q1'⟩ :: ⟨true, 1, q2'⟩ ::
      ⟨k3, a3 + 1, q3⟩ :: qs3)
      ((G.node x0 :: x0 :: fe :: r1).map fun x => h (G.icpH x0 x)) ++ G0.cpring x0') u ↔
      NotImage (fun x => h (G.icpH x0 x)) u ∨ F1 u := by
    intro u
    rw [hWF, fband_cons, hband]
    have key : (NotImage h u ∨ G0.cface u (h (G.ecpH x0).pt) ∨ F1 u) ↔
        NotImage (fun x => h (G.icpH x0 x)) u ∨ F1 u := by
      by_cases hi : NotImage h u
      · have : NotImage (fun x => h (G.icpH x0 x)) u := fun x => hi _
        tauto
      · simp only [NotImage, not_forall, not_not] at hi
        obtain ⟨w, rfl⟩ := hi
        have hni : ¬ NotImage h (h w) := fun hn => hn w rfl
        rcases G.fband_icpH x0 w with ⟨x, hwx⟩ | hpw
        · have hcu : G0.cface (h w) (h (G.icpH x0 x)) := (hh.cface _ _).2 hwx
          have hnc : ¬ G0.cface (h w) (h (G.ecpH x0).pt) := by
            rw [hh.cface]
            exact fun hc => not_cface_ecpH_pt_icpH _ _ hpr x (cface_trans (cface_symm hc) hwx)
          rw [hQc hcu]
          have hni' : ¬ NotImage (fun x => h (G.icpH x0 x)) (h (G.icpH x0 x)) :=
            fun hn => hn x rfl
          have : F1 (h w) ↔ F1 (h (G.icpH x0 x)) := fband_of_cface hcu
          tauto
        · have hcu : G0.cface (h w) (h (G.ecpH x0).pt) := (hh.cface _ _).2 (cface_symm hpw)
          have hni' : NotImage (fun x => h (G.icpH x0 x)) (h w) := by
            intro y hy
            have := hh.inj hy
            exact not_cface_ecpH_pt_icpH _ _ hpr y (this ▸ hpw)
          tauto
    rw [← key, ← hErH u]
    exact or_left_comm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hr]
  rotate_left 2
  · exact simple_of_fband_iff hsimp' hWF hWL
  · exact hband'
  · simp only [rqsFit]
    refine ⟨?_, hF1, by rw [harv2'], hF2, ?_, q3v3, rqsFit_comp har1 hfit3⟩
    · rw [← arity_of_cface hhnu0, Ea1]
      omega
    · rw [Ea3]
      omega
  · intro u hu hni hnF
    by_cases hc : G0.cface (h (G.ecpH x0).pt) u
    · cases hk2 : k2
      · have hb := hR hk2
        apply goodRingArity_of_badRingArity
        rw [← arity_of_cface hc, Ea2]
        simpa using hb
      · exfalso
        rw [simple_append_iff] at hsimp
        refine hsimp.2.2 (h (G.ecpH x0).pt) ?_ ⟨u, hu, hc⟩
        simp only [List.map_cons, rqsWalk, hk2, ite_true, List.mem_append, List.mem_cons]
        tauto
    · have h1 := (hband' u).2 (Or.inl hni)
      rw [hWF, fband_cons] at h1
      have hrH : ¬ (G0.cface u (h (G.icpH x0 x0)) ∨ G0.fband (List.map h
          ((G.ecpH x0).map.node (G.ecpH x0).pt :: (G.ecpH x0).pt :: G.icpH x0 fe ::
            r1.map (G.icpH x0))) u) := by
        rw [hErH]
        rintro (h2 | h2)
        · exact hc (cface_symm h2)
        · exact hnF h2
      refine hring u hu ?_ (fun h2 => hrH (Or.inr h2))
      rcases h1 with h1 | h1
      · exact absurd (Or.inl h1) hrH
      · rcases (hband u).1 h1 with h2 | h2
        · exact h2
        · exact absurd (Or.inr h2) hrH

end StepH2

private lemma cfquizH_true (rq1 : RingQuestion) (a2 : ℕ) (q2 : Question)
    (rqs' : Question → Question → List RingQuestion)
    (hb : badSmallArity (smallQarity (a2 + 1)) = false)
    (hne : cfquizH rq1 ⟨true, a2, q2⟩ rqs' ≠ []) :
    ∃ q1' q2', cfquizH rq1 ⟨true, a2, q2⟩ rqs' = rqs' q1' q2' ∧
      ((q2 = .ask0 ∧ q2' = .ask0 ∧ (∀ (G0 : Hypermap) (y : G0.Dart),
          G0.walkq y q1' = y :: G0.walkq (G0.qstepR y) rq1.question) ∧
          flatq q1' = (smallQarity (a2 + 1)).toNat :: flatq rq1.question) ∨
        (rq1.question = .ask0 ∧ q1' = .ask0 ∧ (∀ (G0 : Hypermap) (y : G0.Dart),
          G0.walkq y q2' = y :: G0.walkq (G0.qstepL y) q2) ∧
          flatq q2' = (smallQarity (a2 + 1)).toNat :: flatq q2)) := by
  obtain ⟨k1, a1, q1⟩ := rq1
  cases q1 <;> cases q2 <;> cases k1 <;>
    simp only [cfquizH, hb, ite_true, Bool.false_eq_true, ite_false, ne_eq,
      not_true_eq_false] at hne ⊢ <;>
    exact ⟨_, _, rfl, by simp [walkq, flatq]⟩

private lemma cfquizH_false (rq1 : RingQuestion) (a2 : ℕ) (q2 : Question)
    (rqs' : Question → Question → List RingQuestion)
    (hne : cfquizH rq1 ⟨false, a2, q2⟩ rqs' ≠ []) :
    badRingArity (a2 + 1) = false ∧ rq1.question = .ask0 ∧ q2 = .ask0 ∧
      cfquizH rq1 ⟨false, a2, q2⟩ rqs' = rqs' .ask0 .ask0 := by
  obtain ⟨k1, a1, q1⟩ := rq1
  by_cases hb : badRingArity (a2 + 1) = true
  · simp [cfquizH, hb] at hne
  simp only [Bool.not_eq_true] at hb
  cases q1 <;> cases q2 <;> simp [cfquizH, hb] at hne ⊢

section StepH3

open EcpDart

variable {G : Hypermap} {x0 : G.Dart}

/-- The `H` case of Gonthier's `cfquizP`: the ring questions computed by `cfquizH` are proper
for the map before the `H` step. -/
private lemma rqsProper_ecpH {G0 : Hypermap} {x0' : G0.Dart}
    (hpr : G.ProperCpring x0) (hlong : G.LongCpring x0) (hsim : G.Simple (G.cpring x0))
    {h : (G.ecpH x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpH x0).pt h)
    {rq1 rq2 rq3 : RingQuestion} {qs3 : List RingQuestion}
    (hq : RqsProper x0' (G.ecpH x0).pt h (rq1 :: rq2 :: rq3 :: qs3))
    (hne : cfquizH rq1 rq2 (rqsH rq1 rq3 qs3) ≠ []) :
    RqsProper x0' x0 (fun x => h (G.icpH x0 x)) (cfquizH rq1 rq2 (rqsH rq1 rq3 qs3)) := by
  obtain ⟨k1, a1, q1⟩ := rq1
  obtain ⟨k2, a2, q2⟩ := rq2
  obtain ⟨k3, a3, q3⟩ := rq3
  have hr : G.cpring x0 = G.node x0 :: x0 :: (G.cpring x0).drop 2 := head_proper_cpring G x0 hpr
  have hfit := hq.fit
  rw [cpring_ecpH G x0 hpr] at hfit
  obtain ⟨-, q1nu0, Ea2, q2u0, -⟩ := hfit
  dsimp only at Ea2
  rw [arity_ecpH_pt hpr] at Ea2
  have hnd := G.cpring_uniq x0
  rw [hr] at hnd
  have hv1 : G.icpH x0 (G.node x0) ∉ (G.ecpH x0).map.cpring (G.ecpH x0).pt := by
    rw [icpH_mem_cpring_ecpH hpr]
    exact fun hm => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ hm)
  have hv2 : G.icpH x0 x0 ∉ (G.ecpH x0).map.cpring (G.ecpH x0).pt := by
    rw [icpH_mem_cpring_ecpH hpr]
    exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have hiX : (icp icpX : (G.ecpH x0).map.Dart) ∉ (G.ecpH x0).map.cpring (G.ecpH x0).pt := by
    rw [mem_cpring_ecpH hpr]
    rintro (h1 | h1 | ⟨y, -, h1⟩) <;> cases h1
  have hn1 : G0.node (h (G.icpH x0 (G.node x0))) = h (icp (icp icpX)) := by
    rw [← hh.node _ hv1, ecpH_node_v1 hpr]
  have en_v1 : G0.edge (G0.node (h (G.icpH x0 (G.node x0)))) =
      h ((G.ecpH x0).map.node (G.ecpH x0).pt) := by
    rw [hn1, ← hh.edge, ecpH_node_pt hpr]
    rfl
  have hcu1 : G0.cface (h (G.ecpH x0).pt) (G0.node (h (G.icpH x0 (G.node x0)))) := by
    rw [hn1, hh.cface, cface_ecpH_pt_iff hpr]
    simp
  have hn2 : G0.node (h (G.icpH x0 x0)) = h (icp icpX) := by
    rw [← hh.node _ hv2, ecpH_node_v2 hpr]
  have enn_v2 : G0.edge (G0.node (G0.node (h (G.icpH x0 x0)))) = h (G.ecpH x0).pt := by
    rw [hn2, ← hh.node _ hiX, ecpH_node_icpX hpr, ← hh.edge]
    rfl
  have hcu2 : G0.cface (h (G.ecpH x0).pt) (G0.node (h (G.icpH x0 x0))) := by
    have := cface_edge_node (G0.node (h (G.icpH x0 x0)))
    rwa [enn_v2] at this
  have hcv : G0.cface (h ((G.ecpH x0).map.node (G.ecpH x0).pt)) (h (G.icpH x0 (G.node x0))) :=
    (hh.cface _ _).2 (G.cface_node_ecpH x0 hpr)
  have hk1 := fband_ite_cface (cface_symm hcv) k1
  have core := rqsProper_ecpH_core hpr hlong hsim hh hq
  cases k2
  · obtain ⟨hb, hq1, rfl, hc⟩ :=
      cfquizH_false ⟨k1, a1, q1⟩ a2 q2 (rqsH ⟨k1, a1, q1⟩ ⟨k3, a3, q3⟩ qs3) hne
    dsimp only at hq1
    subst hq1
    rw [hc]
    refine core .ask0 .ask0 (fun u => ?_) ?_ (by simp [Fitq, walkq, flatq])
      (by simp [Fitq, walkq, flatq]) (fun _ => hb)
    · simp only [walkq, List.append_nil, Bool.false_eq_true, ite_false, fband_append,
        fband_cons, fband_nil_iff, or_false]
      exact or_comm.trans (or_congr Iff.rfl (hk1 u))
    · cases k1 <;> simp [walkq]
  · by_cases hb : badSmallArity (smallQarity (a2 + 1)) = true
    · simp [cfquizH, hb] at hne
    simp only [Bool.not_eq_true] at hb
    obtain ⟨q1', q2', hc, hcase⟩ := cfquizH_true ⟨k1, a1, q1⟩ a2 q2
      (rqsH ⟨k1, a1, q1⟩ ⟨k3, a3, q3⟩ qs3) hb hne
    rw [hc]
    rcases hcase with ⟨rfl, rfl, hw, hf⟩ | ⟨hq1, rfl, hw, hf⟩
    · have hw' := hw G0 (G0.node (h (G.icpH x0 (G.node x0))))
      rw [qstepR, en_v1] at hw'
      have e1 : ∀ u, G0.cface u (G0.node (h (G.icpH x0 (G.node x0)))) ↔
          G0.cface u (h (G.ecpH x0).pt) := fun u =>
        ⟨fun h1 => cface_trans h1 (cface_symm hcu1), fun h1 => cface_trans h1 hcu1⟩
      refine core q1' .ask0 (fun u => ?_) ?_ ?_ (by simp [Fitq, walkq, flatq]) (by nofun)
      · rw [hw']
        simp only [walkq, List.append_nil, ite_true, fband_append, fband_cons, fband_nil_iff,
          or_false]
        have hA := hk1 u
        have hB := e1 u
        constructor
        · rintro ((ha | hb | hc) | hd)
          · exact Or.inr (Or.inl (Or.inl (hA.1 ha)))
          · exact Or.inr (Or.inr (hB.1 hb))
          · exact Or.inr (Or.inl (Or.inr hc))
          · exact Or.inl hd
        · rintro (hd | (ha | hc) | hb)
          · exact Or.inr hd
          · exact Or.inl (Or.inl (hA.2 ha))
          · exact Or.inl (Or.inr (Or.inr hc))
          · exact Or.inl (Or.inr (Or.inl (hB.2 hb)))
      · rw [hw']
        cases k1 <;> simp [walkq]
      · unfold Fitq at q1nu0 ⊢
        rw [hw', hf, List.map_cons, ← q1nu0, ← arity_of_cface hcu1, Ea2,
          smallQarity_toNat hb]
    · dsimp only at hq1
      subst hq1
      have hw' := hw G0 (G0.node (h (G.icpH x0 x0)))
      rw [qstepL, enn_v2] at hw'
      have e2 : ∀ u, G0.cface u (G0.node (h (G.icpH x0 x0))) ↔
          G0.cface u (h (G.ecpH x0).pt) := fun u =>
        ⟨fun h1 => cface_trans h1 (cface_symm hcu2), fun h1 => cface_trans h1 hcu2⟩
      refine core .ask0 q2' (fun u => ?_) ?_ (by simp [Fitq, walkq, flatq]) ?_ (by nofun)
      · rw [hw']
        simp only [walkq, List.append_nil, ite_true, fband_append, fband_cons, fband_nil_iff,
          or_false]
        have hA := hk1 u
        have hB := e2 u
        constructor
        · rintro (ha | hd | hb | hw)
          · exact Or.inr (Or.inl (hA.1 ha))
          · exact Or.inl hd
          · exact Or.inr (Or.inr (Or.inl (hB.1 hb)))
          · exact Or.inr (Or.inr (Or.inr hw))
        · rintro (hd | ha | hb | hw)
          · exact Or.inr (Or.inl hd)
          · exact Or.inl (hA.2 ha)
          · exact Or.inr (Or.inr (Or.inl (hB.2 hb)))
          · exact Or.inr (Or.inr (Or.inr hw))
      · rw [hw']
        cases k1 <;> simp [walkq]
      · unfold Fitq at q2u0 ⊢
        rw [hw', hf, List.map_cons, ← q2u0, ← arity_of_cface hcu2, Ea2,
          smallQarity_toNat hb]

end StepH3

/-! ### The induction of Gonthier's `cfquizP` -/

section CfQuizP

open EcpDart

private lemma embedProps_ecpR {G0 G : Hypermap} {x0 : G.Dart} (n : ℕ) {h : G.Dart → G0.Dart}
    (hh : EmbedProps (G.ecpR x0 n).pt h) : EmbedProps x0 h where
  inj := hh.inj
  edge := hh.edge
  node x hx := hh.node x (by rw [cpring_ecpR, mem_rot]; exact hx)
  cface := hh.cface

private lemma embedProps_icpY {G0 G : Hypermap} {x0 : G.Dart} (hpr : G.ProperCpring x0)
    {h : (G.ecpY x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpY x0).pt h) :
    EmbedProps x0 (fun x => h (G.icpY x0 x)) where
  inj := hh.inj.comp (G.icpY_inj x0)
  edge x := by
    show h (G.icpY x0 (G.edge x)) = G0.edge (h (G.icpY x0 x))
    rw [← icpY_edge, hh.edge]
  node x hx := by
    have hr := head_proper_cpring G x0 hpr
    have h1 : x ≠ G.node x0 := fun e => hx (by rw [hr, e]; simp)
    have h2 : x ≠ x0 := fun e => hx (by rw [hr, e]; simp)
    show h (G.icpY x0 (G.node x)) = G0.node (h (G.icpY x0 x))
    rw [← icpY_node G x0 h1 h2]
    apply hh.node
    rw [icpY_mem_cpring_ecpY]
    exact fun hm => hx (List.mem_of_mem_tail hm)
  cface x y := (hh.cface _ _).trans (G.cface_icpY x0 x y)

private lemma embedProps_icpH {G0 G : Hypermap} {x0 : G.Dart} (hpr : G.ProperCpring x0)
    (hlong : G.LongCpring x0)
    {h : (G.ecpH x0).map.Dart → G0.Dart} (hh : EmbedProps (G.ecpH x0).pt h) :
    EmbedProps x0 (fun x => h (G.icpH x0 x)) where
  inj := hh.inj.comp (G.icpH_inj x0)
  edge x := by
    show h (G.icpH x0 (G.edge x)) = G0.edge (h (G.icpH x0 x))
    rw [← icpH_edge, hh.edge]
  node x hx := by
    have hr := head_long_cpring G x0 hlong
    have h1 : x ≠ G.node x0 := fun e => hx (by rw [hr, e]; simp)
    have h2 : x ≠ x0 := fun e => hx (by rw [hr, e]; simp)
    have h3 : x ≠ G.face (G.edge x0) := fun e => hx (by rw [hr, e]; simp)
    show h (G.icpH x0 (G.node x)) = G0.node (h (G.icpH x0 x))
    rw [← icpH_node G x0 h1 h2 h3]
    apply hh.node
    rw [icpH_mem_cpring_ecpH hpr]
    exact fun hm => hx (List.mem_of_mem_drop hm)
  cface x y := (hh.cface _ _).trans (G.cface_icpH x0 x y)

private lemma simple_cpring_of {cp : Cprog} (hcp : cp = [] ∨ configProg cp = true) :
    (cpmap cp).map.Simple ((cpmap cp).map.cpring (cpmap cp).pt) := by
  rcases hcp with rfl | hcp
  · show cpmap0.Simple (cpmap0.cpring true)
    rw [cpring0]
    simp [Simple, cpmap0_cface]
  · exact (simple_append_iff.1 (cpmap_simple hcp)).1

private lemma cubicProg_of {cp : Cprog} (hcp : cp = [] ∨ configProg cp = true) :
    cubicProg cp = true := by
  rcases hcp with rfl | hcp
  · rfl
  · exact cubicProg_of_configProg hcp

/-- Gonthier's `cfquizP`, generalized over the embedding `h` of the intermediate map
`cpmap cp` into the final map `G0`: proper ring questions for `cpmap cp` whose quiz is not
`noquiz` give good ring arities and a valid quiz for the ring of `G0`. -/
private theorem cfquizP_gen {G0 : Hypermap} {x0' : G0.Dart} :
    ∀ (cp : Cprog), (cp = [] ∨ configProg cp = true) →
    ∀ (h : (cpmap cp).map.Dart → G0.Dart), EmbedProps (cpmap cp).pt h →
    ∀ qs, RqsProper x0' (cpmap cp).pt h qs → isQuizR (cfquizRec qs cp) = true →
    (∀ u ∈ G0.cpring x0', GoodRingArity u) ∧ ∃ x, ValidQuiz (G0.cpring x0') x (cfquizRec qs cp)
  | [], _, h, hh, qs, hq, hR => cfquizP_nil hh hq hR
  | s :: cp, hcp, h, hh, qs, hq, hR => by
    have hcp' : configProg (s :: cp) = true := by
      rcases hcp with h' | h'
      · cases h'
      · exact h'
    rcases qs with _ | ⟨rq1, _ | ⟨rq2, _ | ⟨rq3, qs3⟩⟩⟩
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    cases s with
    | r n =>
      have hcp2 : cp = [] ∨ configProg cp = true := Or.inr (by simpa [configProg] using hcp')
      exact cfquizP_gen cp hcp2 h (embedProps_ecpR n hh) _ (rqsProper_ecpR n hq) hR
    | y =>
      have hcp2 : cp = [] ∨ configProg cp = true := by
        cases cp with
        | nil => exact Or.inl rfl
        | cons s' cp' => exact Or.inr (by simpa [configProg] using hcp')
      have hpr := cpmap_proper (cubicProg_of hcp2)
      have hne : cfquizY rq1 rq2 (rqsY rq1 rq3 qs3) ≠ [] := by
        intro he
        have : isQuizR (cfquizRec (cfquizY rq1 rq2 (rqsY rq1 rq3 qs3)) cp) = true := hR
        rw [he, isQuizR_cfquizRec_nil] at this
        exact Bool.false_ne_true this
      exact cfquizP_gen cp hcp2 _ (embedProps_icpY hpr hh) _
        (rqsProper_ecpY hpr (simple_cpring_of hcp2) hh hq hne) hR
    | h =>
      have hcp2 : configProg cp = true := by simpa [configProg] using hcp'
      have hpr := cpmap_proper (cubicProg_of_configProg hcp2)
      have hlong := cfmap_long hcp2
      have hne : cfquizH rq1 rq2 (rqsH rq1 rq3 qs3) ≠ [] := by
        intro he
        have : isQuizR (cfquizRec (cfquizH rq1 rq2 (rqsH rq1 rq3 qs3)) cp) = true := hR
        rw [he, isQuizR_cfquizRec_nil] at this
        exact Bool.false_ne_true this
      exact cfquizP_gen cp (Or.inr hcp2) _ (embedProps_icpH hpr hlong hh) _
        (rqsProper_ecpH hpr hlong (simple_cpring_of (Or.inr hcp2)) hh hq hne) hR
    | r' => simp [configProg] at hcp'
    | u => simp [configProg] at hcp'
    | k => simp [configProg] at hcp'
    | a => simp [configProg] at hcp'

end CfQuizP

section CfQuizTop

open EcpDart

private lemma cfquizY_length (rq1 rq2 : RingQuestion) (rqs' : Question → List RingQuestion)
    (n : ℕ) (hn : ∀ q, (rqs' q).length = n) :
    cfquizY rq1 rq2 rqs' = [] ∨ (cfquizY rq1 rq2 rqs').length = n := by
  obtain ⟨k1, a1, q1⟩ := rq1
  obtain ⟨k2, a2, q2⟩ := rq2
  simp only [cfquizY]
  split_ifs <;> (try split) <;> simp [hn]

private lemma cfquizH_length (rq1 rq2 : RingQuestion)
    (rqs' : Question → Question → List RingQuestion) (n : ℕ)
    (hn : ∀ q q', (rqs' q q').length = n) :
    cfquizH rq1 rq2 rqs' = [] ∨ (cfquizH rq1 rq2 rqs').length = n := by
  obtain ⟨k1, a1, q1⟩ := rq1
  obtain ⟨k2, a2, q2⟩ := rq2
  simp only [cfquizH]
  split_ifs <;> (try split) <;> simp [hn]

/-- Gonthier's `cp_ok`: a nonempty program on which `cfquizRec`, started from ring questions
as many as the ring faces, returns a quiz other than `noquiz` is a configuration program. -/
private lemma configProg_of_isQuizR : ∀ (cp : Cprog) (qs : List RingQuestion), cp ≠ [] →
    qs.length = cprsize cp → isQuizR (cfquizRec qs cp) = true → configProg cp = true
  | [], _, hne, _, _ => absurd rfl hne
  | s :: cp, qs, _, hl, hR => by
    rcases qs with _ | ⟨rq1, _ | ⟨rq2, _ | ⟨rq3, qs3⟩⟩⟩
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    · exact absurd hR (by simp [cfquizRec, isQuizR_noquiz])
    cases s with
    | r n =>
      have hR' : isQuizR (cfquizRec (rotr n (rq1 :: rq2 :: rq3 :: qs3)) cp) = true := hR
      cases cp with
      | nil => simp [cprsize] at hl
      | cons s' cp' =>
        have := configProg_of_isQuizR (s' :: cp') _ (List.cons_ne_nil _ _)
          (by rw [length_rotr]; simpa [cprsize] using hl) hR'
        simpa [configProg] using this
    | y =>
      cases cp with
      | nil => rfl
      | cons s' cp' =>
        have hR' : isQuizR (cfquizRec (cfquizY rq1 rq2 (rqsY rq1 rq3 qs3)) (s' :: cp')) =
          true := hR
        rcases cfquizY_length rq1 rq2 (rqsY rq1 rq3 qs3) (qs3.length + 2)
          (fun q => by simp [rqsY]) with he | he
        · rw [he, isQuizR_cfquizRec_nil] at hR'
          exact absurd hR' Bool.false_ne_true
        · have := configProg_of_isQuizR (s' :: cp') _ (List.cons_ne_nil _ _)
            (by rw [he]; simp only [cprsize, List.length_cons] at hl; omega) hR'
          simpa [configProg] using this
    | h =>
      have hR' : isQuizR (cfquizRec (cfquizH rq1 rq2 (rqsH rq1 rq3 qs3)) cp) = true := hR
      cases cp with
      | nil => simp [cprsize] at hl
      | cons s' cp' =>
        rcases cfquizH_length rq1 rq2 (rqsH rq1 rq3 qs3) (qs3.length + 3)
          (fun q q' => by simp [rqsH]) with he | he
        · rw [he, isQuizR_cfquizRec_nil] at hR'
          exact absurd hR' Bool.false_ne_true
        · have := configProg_of_isQuizR (s' :: cp') _ (List.cons_ne_nil _ _)
            (by rw [he]; simp only [cprsize, List.length_cons] at hl; omega) hR'
          simpa [configProg] using this
    | r' => simp [cfquizRec, isQuizR_noquiz] at hR
    | u => simp [cfquizRec, isQuizR_noquiz] at hR
    | k => simp [cfquizRec, isQuizR_noquiz] at hR
    | a => simp [cfquizRec, isQuizR_noquiz] at hR

private lemma rqsFit_init {G : Hypermap} : ∀ p : List G.Dart,
    rqsFit id (List.replicate p.length (⟨false, 0, .ask0⟩ : RingQuestion)) p
  | [] => trivial
  | x :: p => ⟨by simp, by simp [Fitq, flatq, walkq], rqsFit_init p⟩

private lemma rqsWalk_init {G : Hypermap} : ∀ p : List G.Dart,
    rqsWalk G (List.replicate p.length (⟨false, 0, .ask0⟩ : RingQuestion)) p = []
  | [] => rfl
  | x :: p => by
    simp only [List.length_cons, List.replicate_succ, rqsWalk, Bool.false_eq_true, ite_false,
      List.nil_append, walkq, rqsWalk_init p]

/-- The initial ring questions of Gonthier's `cfquizP`: `cprsize cp` empty questions are
proper for the identity embedding of `cpmap cp`. -/
private lemma rqsProper_init {cp : Cprog} (hcp : configProg cp = true) :
    RqsProper (cpmap cp).pt (cpmap cp).pt id
      (List.replicate (cprsize cp) (⟨false, 0, .ask0⟩ : RingQuestion)) := by
  rw [← size_ring_cpmap cp]
  refine ⟨rqsFit_init _, fun u _ hn => absurd rfl (hn u), ?_, fun u => ?_⟩
  · rw [List.map_id, rqsWalk_init, List.nil_append]
    exact simple_cpring_of (Or.inr hcp)
  · rw [List.map_id, rqsWalk_init, List.nil_append]
    exact ⟨Or.inr, fun h => h.resolve_left fun hn => hn u rfl⟩

/-- Gonthier's `cfquizP` (with `cp_ok`): a configuration whose quiz is not `noquiz` has a
configuration program whose kernel has radius two, good ring arities, and a valid quiz for
the ring of its map. -/
private theorem cfquizP {cf : Config} (hR : isQuizR (cfquiz cf) = true) :
    configProg cf.prog = true ∧ cpradius2 cf.prog (cpksize cf.prog) = true ∧
      (∀ u ∈ (cfmap cf).map.cpring (cfmap cf).pt, GoodRingArity u) ∧
      ∃ x, ValidQuiz ((cfmap cf).map.cpring (cfmap cf).pt) x (cfquiz cf) := by
  unfold cfquiz at hR ⊢
  by_cases hrad : cpradius2 cf.prog (cpksize cf.prog) = true
  · rw [ite_eq_left hrad] at hR ⊢
    have hne : cf.prog ≠ [] := by
      rintro he
      rw [he] at hrad
      exact Bool.false_ne_true hrad
    have hcp := configProg_of_isQuizR cf.prog _ hne (List.length_replicate ..) hR
    exact ⟨hcp, hrad, cfquizP_gen cf.prog (Or.inr hcp) id ⟨Function.injective_id,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩ _ (rqsProper_init hcp) hR⟩
  · rw [ite_eq_right hrad] at hR
    exact absurd hR (by simp [isQuizR_noquiz])

/-- The kernel of the ring of a configuration map is the face band of its kernel
transversal. -/
private lemma kernel_rev_cpring_iff {cp : Cprog} (hcp : configProg cp = true)
    (x : (cpmap cp).map.Dart) :
    (cpmap cp).map.kernel ((cpmap cp).map.cpring (cpmap cp).pt).reverse x ↔
      (cpmap cp).map.fband (cpker cp) x := by
  unfold kernel
  rw [fband_reverse]
  have hc := cpmap_cover hcp x
  rw [fband_append] at hc
  obtain ⟨-, -, hd⟩ := simple_append_iff.1 (cpmap_simple hcp)
  refine ⟨fun hn => hc.resolve_left hn, ?_⟩
  rintro hk ⟨y, hy, hxy⟩
  exact hd y hy ((fband_of_cface hxy).1 hk)

/-- Gonthier's `cpradius2P`: if `cpradius2 cp i` holds for some `i ≤ cpksize cp`, the kernel
of the ring of `cpmap cp` has radius two. -/
private theorem cpradius2P {cp : Cprog} (hcp : configProg cp = true) :
    ∀ i, i ≤ cpksize cp → cpradius2 cp i = true →
      Radius2 {x | (cpmap cp).map.kernel ((cpmap cp).map.cpring (cpmap cp).pt).reverse x}
  | 0, _, h => absurd h (by simp [cpradius2])
  | i + 1, hi, h => by
    rw [cpradius2] at h
    split_ifs at h with hall
    swap
    · exact cpradius2P hcp i (by omega) h
    have hi' : i < cpksize cp := by omega
    have hkl := size_cpker hcp
    set x0 := (cpker cp).getD i (cpmap cp).pt with hx0
    have hx0k : x0 ∈ cpker cp := by
      rw [hx0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    have hm0 := properCpmask_cfmask1 cp i
    have hm1' := cpadj_proper cp _ hm0
    have hm1 : properCpmask cp ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ = true := by
      rw [properCpmask_iff] at hm0 hm1' ⊢
      exact ⟨hm0.1, hm1'.2⟩
    have hm2' := cpadj_proper cp _ hm1
    rw [properCpmask_iff] at hm2'
    have hk2 : bmask (cpadj ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ cp).kernel
        (cpker cp) = cpker cp := by
      have : (cpadj ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ cp).kernel =
          List.replicate (cpker cp).length true := by
        rw [List.eq_replicate_iff, hm2'.2, hkl]
        refine ⟨rfl, fun b hb => ?_⟩
        simpa using List.all_eq_true.1 hall b hb
      rw [this, bmask_replicate_true]
    have hcm1 : cpmask ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ cp =
        bmask (cpadj (cfmask1 cp i) cp).kernel (cpker cp) := by
      simp only [cpmask, cfmask1, bmask_replicate_false, List.nil_append]
    refine ⟨x0, (kernel_rev_cpring_iff hcp x0).2 ⟨x0, hx0k, (cpmap cp).map.cface_refl _⟩,
      fun y hy => ?_⟩
    have hyk := (kernel_rev_cpring_iff hcp y).1 hy
    have hy2 : (cpmap cp).map.fband
        (cpmask (cpadj ⟨(cfmask1 cp i).ring, (cpadj (cfmask1 cp i) cp).kernel⟩ cp) cp) y := by
      rw [cpmask, fband_append, hk2]
      exact Or.inr hyk
    obtain ⟨z, hz, hyz⟩ := (cpmask_adj hcp hm1 y).1 hy2
    rw [hcm1] at hz
    have hzk : z ∈ cpker cp := (bmask_sublist _ _).subset hz
    have hz1 : (cpmap cp).map.fband (cpmask (cpadj (cfmask1 cp i) cp) cp) z := by
      rw [cpmask, fband_append]
      exact Or.inr ⟨z, hz, (cpmap cp).map.cface_refl _⟩
    obtain ⟨w, hw, hzw⟩ := (cpmask_adj hcp hm0 z).1 hz1
    rw [cpmask1 hi' hcp, List.mem_singleton] at hw
    subst hw
    exact ⟨z, (kernel_rev_cpring_iff hcp z).2 ⟨z, hzk, (cpmap cp).map.cface_refl _⟩, hyz,
      adj_symm (cpmap_plain (cubicProg_of_configProg hcp)) hzw⟩

end CfQuizTop

end Hypermap

open Hypermap

/-- **Soundness of configuration quizzes for embeddability** (Gonthier's `embeddable_cfquiz`):
a configuration whose quiz is not `noquiz` is embeddable with its ring. -/
theorem embeddable_cfquiz {cf : Config} (h : isQuizR (cfquiz cf) = true) :
    (cfmap cf).map.Embeddable (cfring cf) := by
  obtain ⟨hcp, hrad, hring, -⟩ := cfquizP h
  have hcub := cubicProg_of_configProg hcp
  exact
    { plain := cpmap_plain hcub
      quasicubic := cpmap_cubic hcub
      ucycle := ucycle_rev_cpring _ _
      connected := cpmap_connected hcub
      simple := (simple_cpring_of (Or.inr hcp)).reverse
      planar := cpmap_planar hcub
      bridgeless := cpmap_bridgeless hcub
      ring_arity := fun x hx => hring x (List.mem_reverse.1 hx)
      kernel_radius2 := cpradius2P hcp _ le_rfl hrad }

/-- **Soundness of configuration quizzes** (Gonthier's `valid_cfquiz`): a configuration whose
quiz is not `noquiz` has a dart at which its quiz is valid for its ring. -/
theorem valid_cfquiz {cf : Config} (h : isQuizR (cfquiz cf) = true) :
    ∃ u, ValidQuiz (cfring cf) u (cfquiz cf) := by
  obtain ⟨-, -, -, x, hx⟩ := cfquizP h
  refine ⟨x, hx.quizR, hx.fit, hx.simple, fun y => (hx.fband_iff y).trans ?_⟩
  unfold kernel cfring
  rw [fband_reverse]

end MetaMathlibExt.FourColor
