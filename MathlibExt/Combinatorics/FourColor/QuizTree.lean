/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/quiztree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfQuiz

/-!
# Quiz trees

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`quiztree.v`).

The quizzes of a sequence of configurations, and of their rotations and reflections, are stored
in a tree indexed by the arities of the three regions around the central node of each quiz, so
that the reducibility search of `RedPart` does one lookup per triangle of a part. Middle nodes
branch on the arities `5, 6, 7, 8`; the top node branches on arities below `9` and on `9`, `10`
and `11` (only the central region can be larger than `8`, so those quizzes are not rotated).

## Main definitions

* `QuizTree`: the tree type, with `leaf` lists of question triples.
* `cfquizTree`: the quiz tree of a list of configurations.
* `QuizTree.get1`, `QuizTree.truncate`: lookups.
* `Hypermap.QztFit`: some quiz stored in a tree fits at the node of a dart.

## Main results

* `exists_cfquiz_fit_of_qztFit`: in a plain cubic map, a fit of the quiz tree of a list of
  configurations yields a fit of the quiz of one of them, in the map or in its mirror image.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Quiz trees** (Gonthier's `quiz_tree`): `nil`, a list of `leaf` question triples, a `node`
branching on the arities `5, 6, 7, 8`, or a `hubNode` branching on arities below `9` and on the
arities `9`, `10`, `11`. -/
inductive QuizTree
  /-- The empty tree. -/
  | nil
  /-- A stored question triple followed by the rest of the leaf list. -/
  | leaf (q1 q2 q3 : Question) (t : QuizTree)
  /-- A node branching on the arities `5`, `6`, `7` and `8`. -/
  | node (t5 t6 t7 t8 : QuizTree)
  /-- The top node: arities below `9`, then `9`, `10` and `11`. -/
  | hubNode (t58 t9 t10 t11 : QuizTree)
  deriving DecidableEq, Repr, Inhabited

namespace QuizTree

/-- `proper t` holds when `t ≠ nil`. -/
def proper : QuizTree → Bool
  | nil => false
  | _ => true

/-- `put1 qa qr t` (Gonthier's `qzt_put1`): `t` with the branch for `qa` replaced by its image
under `qr`, descending into the `t58` branch of a `hubNode` for `qa ≤ 8`; other trees are
unchanged. -/
def put1 (qa : Qarity) (qr : QuizTree → QuizTree) : QuizTree → QuizTree
  | node t5 t6 t7 t8 =>
    match qa with
    | .qa5 => node (qr t5) t6 t7 t8
    | .qa6 => node t5 (qr t6) t7 t8
    | .qa7 => node t5 t6 (qr t7) t8
    | .qa8 => node t5 t6 t7 (qr t8)
    | _ => node t5 t6 t7 t8
  | hubNode t58 t9 t10 t11 =>
    match qa with
    | .qa9 => hubNode t58 (qr t9) t10 t11
    | .qa10 => hubNode t58 t9 (qr t10) t11
    | .qa11 => hubNode t58 t9 t10 (qr t11)
    | _ => hubNode (put1 qa qr t58) t9 t10 t11
  | t => t

/-- `put3 qa1 qa2 qa3 q1 q2 q3` (Gonthier's `qzt_put3`): store the triple `(q1, q2, q3)` under
the arities `qa1, qa2, qa3`. -/
def put3 (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) : QuizTree → QuizTree :=
  put1 qa1 (put1 qa2 (put1 qa3 (leaf q1 q2 q3)))

/-- `put3rot` (Gonthier's `qzt_put3rot`): store the three rotations of a triple. -/
def put3rot (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) (t : QuizTree) : QuizTree :=
  put3 qa1 qa2 qa3 q1 q2 q3 (put3 qa2 qa3 qa1 q2 q3 q1 (put3 qa3 qa1 qa2 q3 q1 q2 t))

/-- `put` (Gonthier's `qzt_put`): `put3` if `qa1 > 8`, and `put3rot` otherwise. -/
def put (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) : QuizTree → QuizTree :=
  if 8 < qa1.toNat then put3 qa1 qa2 qa3 q1 q2 q3 else put3rot qa1 qa2 qa3 q1 q2 q3

/-- The empty quiz tree (Gonthier's `qzt_empty`): a `hubNode` over two levels of `node`s. -/
def empty : QuizTree :=
  let mkn (t : QuizTree) := node t t t t
  let n2 := mkn (mkn nil)
  hubNode (mkn n2) n2 n2 n2

/-- `normq` (Gonthier's `normq`): a top `ask1`, `askL` or `askR` node written as the equivalent
`askLR` node. -/
def normq : Question → Question
  | .ask1 qa => .askLR qa .ask0 .ask0
  | .askL qa ql => .askLR qa ql .ask0
  | .askR qa qr => .askLR qa .ask0 qr
  | q => q

/-- `storeQz qz` (Gonthier's `store_qz`): store the quiz `qz`, broken down into the arities of
the three regions around its central node and a triple of residual questions. -/
def storeQz : Quiz → QuizTree → QuizTree
  | .mk (.askR qa1 q1) (.askR qa2 q2) =>
    match normq q1, normq q2 with
    | .askLR qa1r q1l q1r, .askLR qa2r q2l q2r =>
      if qa1r.toNat < qa2r.toNat then put qa1 qa2 qa1r q1l q2 q1r
      else put qa1 qa2r qa2 q1 q2r q2l
    | .askLR qa1r q1l q1r, _ => put qa1 qa2 qa1r q1l q2 q1r
    | _, .askLR qa2r q2l q2r => put qa1 qa2r qa2 q1 q2r q2l
    | _, _ => fun t => t
  | _ => fun t => t

/-- `storeCfQz qz sym` (Gonthier's `store_cf_qz`): store `qz`, and its mirror image unless the
configuration is symmetric. -/
def storeCfQz (qz : Quiz) (sym : Bool) (t : QuizTree) : QuizTree :=
  storeQz qz (if sym then t else storeQz (flipqz qz) t)

/-- The number of triples stored in a tree (Gonthier's `qzt_size`). -/
def size : QuizTree → ℕ
  | leaf _ _ _ t => size t + 1
  | node t5 t6 t7 t8 => size t5 + (size t6 + (size t7 + size t8))
  | hubNode t58 t9 t10 t11 => size t58 + (size t9 + (size t10 + size t11))
  | nil => 0

/-- `get1 qa t` (Gonthier's `qzt_get1`): the subtree of `t` for the arity `qa`, descending into
the `t58` branch of a `hubNode` for `qa ≤ 8`; `nil` if there is none. -/
def get1 (qa : Qarity) : QuizTree → QuizTree
  | node t5 t6 t7 t8 =>
    match qa with
    | .qa5 => t5 | .qa6 => t6 | .qa7 => t7 | .qa8 => t8 | _ => nil
  | hubNode t58 t9 t10 t11 =>
    match qa with
    | .qa9 => t9 | .qa10 => t10 | .qa11 => t11 | _ => get1 qa t58
  | _ => nil

/-- `get3 qa1 qa2 qa3 t` (Gonthier's `qzt_get3`): `get1 qa3 (get1 qa2 (get1 qa1 t))`. -/
def get3 (qa1 qa2 qa3 : Qarity) (t : QuizTree) : QuizTree := get1 qa3 (get1 qa2 (get1 qa1 t))

/-- `truncate t` (Gonthier's `qzt_truncate`): the `t58` branch of a top `hubNode` whose `t58`
is a `node`; `t` otherwise. -/
def truncate : QuizTree → QuizTree
  | hubNode (node t5 t6 t7 t8) _ _ _ => node t5 t6 t7 t8
  | t => t

end QuizTree

/-- **Quiz tree of configurations** (Gonthier's `cfquiz_tree_rec`): store the quiz of each
configuration of `cfs` in `qt` with `storeCfQz`, failing with `nil` if a result is not a
`hubNode`. -/
def cfquizTreeRec : QuizTree → List Config → QuizTree
  | qt, [] => qt
  | qt, cf :: cfs =>
    match QuizTree.storeCfQz (cfquiz cf) cf.sym qt with
    | qt'@(.hubNode _ _ _ _) => cfquizTreeRec qt' cfs
    | _ => .nil

/-- **Quiz tree** (Gonthier's `cfquiz_tree`): `cfquizTreeRec QuizTree.empty cfs`. -/
def cfquizTree (cfs : List Config) : QuizTree := cfquizTreeRec QuizTree.empty cfs

/-- `cfquizTreeRec` on precomputed quizzes: store each pair `(qz, sym)` with `storeCfQz`, failing
with `nil` if a result is not a `hubNode`. -/
def quizTreeOf : QuizTree → List (Quiz × Bool) → QuizTree
  | qt, [] => qt
  | qt, (qz, sym) :: rest =>
    match QuizTree.storeCfQz qz sym qt with
    | qt'@(.hubNode _ _ _ _) => quizTreeOf qt' rest
    | _ => .nil

lemma cfquizTreeRec_eq (qt : QuizTree) (cfs : List Config) :
    cfquizTreeRec qt cfs = quizTreeOf qt (cfs.map fun cf => (cfquiz cf, cf.sym)) := by
  induction cfs generalizing qt with
  | nil => rfl
  | cons cf cfs ih =>
    simp only [cfquizTreeRec, List.map_cons, quizTreeOf]
    split <;> simp_all

namespace Hypermap

variable (G : Hypermap)

/-- The leaf-list test of `QztFit` (Gonthier's `qzt_fitl`): some triple `(q1, q2, q3)` of the
leaf list `t` fits at `qstepR x1`, `qstepR (node x1)` and `qstepR (node (node x1))`. -/
def QztFitl (x1 : G.Dart) : QuizTree → Prop
  | .leaf q1 q2 q3 t =>
    (G.Fitq (G.qstepR x1) q1 ∧ G.Fitq (G.qstepR (G.node x1)) q2 ∧
      G.Fitq (G.qstepR (G.node (G.node x1))) q3) ∨ QztFitl x1 t
  | _ => False

/-- **Quiz tree fit** (Gonthier's `qzt_fit`): the arities of `x1`, `node x1` and
`node (node x1)` are in `[5, 11]` and some triple stored under them fits (`QztFitl`). -/
def QztFit (x1 : G.Dart) (t : QuizTree) : Prop :=
  let a1 := qarityOfNat (G.arity x1)
  let a2 := qarityOfNat (G.arity (G.node x1))
  let a3 := qarityOfNat (G.arity (G.node (G.node x1)))
  a1.toNat = G.arity x1 ∧ a2.toNat = G.arity (G.node x1) ∧
    a3.toNat = G.arity (G.node (G.node x1)) ∧ G.QztFitl x1 (QuizTree.get3 a1 a2 a3 t)

/-! ### Fitting questions, node by node -/

variable {G}

lemma fitq_append_iff {x : G.Dart} {q : Question} {sa : List ℕ} {s : List G.Dart} :
    flatq q ++ sa = (G.walkq x q ++ s).map G.arity ↔ G.Fitq x q ∧ sa = s.map G.arity := by
  rw [List.map_append]
  constructor
  · intro h
    exact List.append_inj h (by simp [G.length_walkq])
  · rintro ⟨h1, h2⟩
    rw [Fitq] at h1
    rw [h1, h2]

lemma fitq_ask0 (x : G.Dart) : G.Fitq x .ask0 := rfl

lemma fitq_ask1 (x : G.Dart) (qa : Qarity) : G.Fitq x (.ask1 qa) ↔ G.arity x = qa.toNat := by
  simp only [Fitq, flatq, walkq, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact eq_comm

lemma fitq_askL (x : G.Dart) (qa : Qarity) (q : Question) :
    G.Fitq x (.askL qa q) ↔ G.arity x = qa.toNat ∧ G.Fitq (G.qstepL x) q := by
  simp only [Fitq, flatq, walkq, List.map_cons, List.cons.injEq]
  rw [eq_comm (a := qa.toNat)]

lemma fitq_askR (x : G.Dart) (qa : Qarity) (q : Question) :
    G.Fitq x (.askR qa q) ↔ G.arity x = qa.toNat ∧ G.Fitq (G.qstepR x) q := by
  simp only [Fitq, flatq, walkq, List.map_cons, List.cons.injEq]
  rw [eq_comm (a := qa.toNat)]

lemma fitq_askLR (x : G.Dart) (qa : Qarity) (ql qr : Question) :
    G.Fitq x (.askLR qa ql qr) ↔
      G.arity x = qa.toNat ∧ G.Fitq (G.qstepL x) ql ∧ G.Fitq (G.qstepR x) qr := by
  rw [Fitq, flatq, walkq, List.map_cons, List.cons.injEq, fitq_append_iff,
    eq_comm (a := qa.toNat)]
  rfl

lemma fitq_askLL (x : G.Dart) (qa : Qarity) (q : Question) :
    G.Fitq x (.askLL qa q) ↔
      G.arity (G.edge (G.node (G.qstepL x))) = qa.toNat ∧ G.Fitq (G.qstepL (G.qstepL x)) q := by
  simp only [Fitq, flatq, walkq, List.map_cons, List.cons.injEq]
  rw [eq_comm (a := qa.toNat)]

lemma fitq_askRR (x : G.Dart) (qa : Qarity) (q : Question) :
    G.Fitq x (.askRR qa q) ↔
      G.arity (G.qstepR x) = qa.toNat ∧ G.Fitq (G.qstepR (G.qstepR x)) q := by
  simp only [Fitq, flatq, walkq, List.map_cons, List.cons.injEq]
  rw [eq_comm (a := qa.toNat)]

lemma fitqz_mk (x : G.Dart) (q0 q1 : Question) :
    G.Fitqz x (.mk q0 q1) ↔ G.Fitq x q0 ∧ G.Fitq (G.edge x) q1 := by
  rw [Fitqz, flatqz, walkqz, fitq_append_iff]
  rfl

/-- Gonthier's `fit_normq`: `normq` does not change the fit of a question. -/
lemma fit_normq (x : G.Dart) (q : Question) : G.Fitq x (QuizTree.normq q) ↔ G.Fitq x q := by
  cases q <;>
    simp only [QuizTree.normq, fitq_askLR, fitq_ask1, fitq_askL, fitq_askR, fitq_ask0,
      and_true, true_and]

/-! ### Mirror images of questions -/

lemma mirror_qstepL (hG : G.PlainCubic) (x : G.Dart) : G.mirror.qstepL x = G.qstepR x := by
  show G.nodePerm.symm (G.face (G.node (G.nodePerm.symm x))) = G.node (G.edge x)
  rw [show G.node (G.nodePerm.symm x) = x from G.nodePerm.apply_symm_apply x,
    Equiv.symm_apply_eq, nodePerm_apply, hG.cubic.node_node, hG.plain.edge_edge]

lemma mirror_qstepR (hG : G.PlainCubic) (x : G.Dart) : G.mirror.qstepR x = G.qstepL x := by
  show G.nodePerm.symm (G.face (G.node x)) = G.node (G.edge (G.node x))
  rw [Equiv.symm_apply_eq, nodePerm_apply, hG.cubic.node_node, hG.plain.edge_edge]

lemma arity_edge_node (x : G.Dart) : G.arity (G.edge (G.node x)) = G.arity x := by
  rw [← arity_face, face_edge_node]

lemma fitq_flipq (hG : G.PlainCubic) (q : Question) (x : G.Dart) :
    G.Fitq x (flipq q) ↔ G.mirror.Fitq x q := by
  induction q generalizing x with
  | ask0 => exact ⟨fun _ => fitq_ask0 (G := G.mirror) x, fun _ => fitq_ask0 x⟩
  | ask1 qa => show G.Fitq x (.ask1 qa) ↔ _; rw [fitq_ask1, fitq_ask1, arity_mirror]
  | askL qa q ih => rw [flipq, fitq_askR, fitq_askL, ih, arity_mirror, mirror_qstepL hG]
  | askR qa q ih => rw [flipq, fitq_askL, fitq_askR, ih, arity_mirror, mirror_qstepR hG]
  | askLR qa ql qr ihl ihr =>
    rw [flipq, fitq_askLR, fitq_askLR, ihl, ihr, arity_mirror, mirror_qstepL hG,
      mirror_qstepR hG]
    tauto
  | askLL qa q ih =>
    rw [flipq, fitq_askRR, fitq_askLL, ih, arity_edge_node (G := G.mirror), arity_mirror,
      mirror_qstepL hG, mirror_qstepL hG]
  | askRR qa q ih =>
    rw [flipq, fitq_askLL, fitq_askRR, ih, arity_edge_node, arity_mirror, mirror_qstepR hG,
      mirror_qstepR hG]

lemma isQuizR_of_flipqz {qz : Quiz} (h : isQuizR (flipqz qz) = true) : isQuizR qz = true := by
  obtain ⟨q0, q1⟩ := qz
  cases q0 <;> cases q1 <;> simp_all [flipqz, isQuizR, isQaskR]

/-- Gonthier's `fitqz_flip`: in a plain cubic map, the mirror image of a quiz `qz` with two
`askR` questions fits at `x` exactly when `qz` fits the mirror map at `face x`. -/
lemma fitqz_flipqz (hG : G.PlainCubic) {qz : Quiz} (hqz : isQuizR qz = true) (x : G.Dart) :
    G.Fitqz x (flipqz qz) ↔ G.mirror.Fitqz (G.face x) qz := by
  obtain ⟨q0, q1⟩ := qz
  cases q0 <;> cases q1 <;> simp only [isQuizR, isQaskR, Bool.false_and, Bool.and_false,
    Bool.false_eq_true] at hqz
  rename_i qa0 q01 qa1 q10
  have e1 : G.mirror.qstepR (G.face x) = G.qstepR (G.edge x) := by
    rw [mirror_qstepR hG, qstepL, qstepR, hG.plain.node_face, hG.plain.edge_edge]
  have e2 : G.mirror.qstepR (G.mirror.edge (G.face x)) = G.qstepR x := by
    show G.mirror.qstepR (G.face (G.node (G.face x))) = _
    rw [mirror_qstepR hG, qstepL, qstepR, hG.plain.node_face, hG.plain.edge_edge,
      hG.plain.node_face]
  have e3 : G.mirror.arity (G.mirror.edge (G.face x)) = G.arity (G.edge x) := by
    show G.mirror.arity (G.face (G.node (G.face x))) = _
    rw [arity_mirror, hG.plain.node_face, arity_face]
  simp only [flipqz]
  rw [fitqz_mk, fitqz_mk, fitq_askR, fitq_askR, fitq_askR, fitq_askR, fitq_flipq hG,
    fitq_flipq hG, e1, e2, e3, arity_mirror, arity_face]
  tauto

end Hypermap

/-! ### Soundness of the quiz tree -/

/-- The quiz stored by `QuizTree.put3 qa1 qa2 qa3 q1 q2 q3` (Gonthier's local `quiz3`):
`mk (askR qa1 (askLR qa3 q1 q3)) (askR qa2 q2)`. -/
def quiz3 (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) : Quiz :=
  .mk (.askR qa1 (.askLR qa3 q1 q3)) (.askR qa2 q2)

namespace QuizTree

/-- Gonthier's `qzt_get_put1`. -/
lemma get1_put1 (qa qa' : Qarity) (qr : QuizTree → QuizTree) (t : QuizTree) :
    (qa = qa' ∧ (t.put1 qa' qr).get1 qa = qr (t.get1 qa)) ∨
      (t.put1 qa' qr).get1 qa = t.get1 qa := by
  induction t with
  | hubNode t58 t9 t10 t11 ih58 =>
    cases qa <;> cases qa' <;> first | exact ih58 | simp [put1, get1]
  | _ => cases qa <;> cases qa' <;> simp [put1, get1]

/-- Gonthier's `qzt_get1_truncate`. -/
lemma get1_truncate {qa : Qarity} {qt : QuizTree} (h : (qt.truncate.get1 qa).proper = true) :
    qt.truncate.get1 qa = qt.get1 qa := by
  rcases qt with _ | _ | _ | ⟨_ | _ | ⟨t5, t6, t7, t8⟩ | _, t9, t10, t11⟩ <;> try rfl
  cases qa <;> simp_all [truncate, get1, proper]

end QuizTree

namespace Hypermap

variable {G : Hypermap}

lemma fitqz_quiz3 (hG : G.PlainCubic) (y : G.Dart) (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) :
    G.Fitqz y (quiz3 qa1 qa2 qa3 q1 q2 q3) ↔
      G.arity (G.face y) = qa1.toNat ∧ G.arity (G.node (G.node (G.face y))) = qa3.toNat ∧
      G.Fitq (G.qstepR (G.face y)) q1 ∧ G.Fitq (G.qstepR (G.node (G.node (G.face y)))) q3 ∧
      G.arity (G.node (G.face y)) = qa2.toNat ∧ G.Fitq (G.qstepR (G.node (G.face y))) q2 := by
  have h1 : G.qstepR y = G.node (G.node (G.face y)) := by rw [qstepR, hG.plain.node_face]
  have h2 : G.qstepL (G.qstepR y) = G.qstepR (G.face y) := by
    rw [h1, qstepL, hG.cubic.node_node_node]; rfl
  have h3 : G.edge y = G.node (G.face y) := (hG.plain.node_face y).symm
  rw [quiz3, fitqz_mk, fitq_askR, fitq_askLR, fitq_askR, h2, h1, h3, ← arity_face y]
  tauto

/-- Gonthier's `qzt_fit_put3`. -/
lemma qztFit_put3 (hG : G.PlainCubic) {x1 : G.Dart} {qa1 qa2 qa3 : Qarity} {q1 q2 q3 : Question}
    {t : QuizTree} (h : G.QztFit x1 (QuizTree.put3 qa1 qa2 qa3 q1 q2 q3 t)) :
    G.Fitqz (G.edge (G.node x1)) (quiz3 qa1 qa2 qa3 q1 q2 q3) ∨ G.QztFit x1 t := by
  obtain ⟨h1, h2, h3, hl⟩ := h
  simp only [QuizTree.get3, QuizTree.put3] at hl
  rcases QuizTree.get1_put1 (qarityOfNat (G.arity x1)) qa1
      (QuizTree.put1 qa2 (QuizTree.put1 qa3 (.leaf q1 q2 q3))) t with ⟨e1, e⟩ | e
  swap
  · rw [e] at hl; exact .inr ⟨h1, h2, h3, hl⟩
  rw [e] at hl
  rcases QuizTree.get1_put1 (qarityOfNat (G.arity (G.node x1))) qa2
      (QuizTree.put1 qa3 (.leaf q1 q2 q3)) _ with ⟨e2, e⟩ | e
  swap
  · rw [e] at hl; exact .inr ⟨h1, h2, h3, hl⟩
  rw [e] at hl
  rcases QuizTree.get1_put1 (qarityOfNat (G.arity (G.node (G.node x1)))) qa3
      (.leaf q1 q2 q3) _ with ⟨e3, e⟩ | e
  swap
  · rw [e] at hl; exact .inr ⟨h1, h2, h3, hl⟩
  rw [e] at hl
  rcases hl with ⟨f1, f2, f3⟩ | hl
  · left
    rw [fitqz_quiz3 hG, face_edge_node]
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    exact ⟨h1.symm, h3.symm, f1, f3, h2.symm, f2⟩
  · exact .inr ⟨h1, h2, h3, hl⟩

/-- Gonthier's `fitqz_rot`. -/
lemma fitqz_rot (hG : G.PlainCubic) (y : G.Dart) (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) :
    G.Fitqz y (quiz3 qa1 qa2 qa3 q1 q2 q3) ↔
      G.Fitqz (G.edge (G.face y)) (quiz3 qa3 qa1 qa2 q3 q1 q2) := by
  rw [fitqz_quiz3 hG, fitqz_quiz3 hG, ← hG.cubic.node_node]
  simp only [hG.cubic.node_node_node]
  tauto

/-- Gonthier's `qzt_fit_put`. -/
lemma qztFit_put (hG : G.PlainCubic) {x1 : G.Dart} {qa1 qa2 qa3 : Qarity} {q1 q2 q3 : Question}
    {t : QuizTree} (h : G.QztFit x1 (QuizTree.put qa1 qa2 qa3 q1 q2 q3 t)) :
    (∃ y, G.Fitqz y (quiz3 qa1 qa2 qa3 q1 q2 q3)) ∨ G.QztFit x1 t := by
  unfold QuizTree.put at h
  split_ifs at h
  · exact (qztFit_put3 hG h).imp_left fun h => ⟨_, h⟩
  rcases qztFit_put3 hG h with h | h
  · exact .inl ⟨_, h⟩
  rcases qztFit_put3 hG h with h | h
  · exact .inl ⟨_, (fitqz_rot hG _ _ _ _ _ _ _).1 h⟩
  rcases qztFit_put3 hG h with h | h
  · exact .inl ⟨_, (fitqz_rot hG _ _ _ _ _ _ _).1 ((fitqz_rot hG _ _ _ _ _ _ _).1 h)⟩
  exact .inr h

/-- Gonthier's `fitqz_swap`. -/
lemma fitqz_swap (hG : G.PlainCubic) (y : G.Dart) (qa1 qa2 qa3 : Qarity) (q1 q2 q3 : Question) :
    G.Fitqz y (quiz3 qa1 qa2 qa3 q1 q2 q3) ↔
      G.Fitqz (G.face y) (.mk (.askR qa1 q1) (.askR qa3 (.askLR qa2 q3 q2))) := by
  have h1 : G.qstepR (G.edge (G.face y)) = G.node (G.face y) := by
    rw [qstepR, hG.plain.edge_edge]
  have h2 : G.arity (G.edge (G.face y)) = G.arity (G.node (G.node (G.face y))) := by
    rw [hG.cubic.node_node, arity_face]
  rw [fitqz_quiz3 hG, fitqz_mk, fitq_askR, fitq_askR, fitq_askLR, h1, h2]
  rw [show G.qstepL (G.node (G.face y)) = G.qstepR (G.node (G.node (G.face y))) from rfl]
  tauto

lemma fitqz_normq_left (y : G.Dart) (qa : Qarity) (q q' : Question) :
    G.Fitqz y (.mk (.askR qa (QuizTree.normq q)) q') ↔ G.Fitqz y (.mk (.askR qa q) q') := by
  rw [fitqz_mk, fitqz_mk, fitq_askR, fitq_askR, fit_normq]

lemma fitqz_normq_right (y : G.Dart) (qa : Qarity) (q q' : Question) :
    G.Fitqz y (.mk q (.askR qa (QuizTree.normq q'))) ↔ G.Fitqz y (.mk q (.askR qa q')) := by
  rw [fitqz_mk, fitqz_mk, fitq_askR, fitq_askR, fit_normq]

/-- Gonthier's `qzt_fit_store`. -/
lemma qztFit_storeQz (hG : G.PlainCubic) {x1 : G.Dart} {qz : Quiz} {t : QuizTree}
    (h : G.QztFit x1 (QuizTree.storeQz qz t)) :
    (isQuizR qz = true ∧ ∃ y, G.Fitqz y qz) ∨ G.QztFit x1 t := by
  obtain ⟨q1, q2⟩ := qz
  cases q1 <;> cases q2 <;> try exact .inr h
  rename_i qa1 q1 qa2 q2
  have hA : ∀ {qa1r q1l q1r}, QuizTree.normq q1 = .askLR qa1r q1l q1r →
      G.QztFit x1 (QuizTree.put qa1 qa2 qa1r q1l q2 q1r t) →
      (isQuizR (.mk (.askR qa1 q1) (.askR qa2 q2)) = true ∧
        ∃ y, G.Fitqz y (.mk (.askR qa1 q1) (.askR qa2 q2))) ∨ G.QztFit x1 t := by
    intro qa1r q1l q1r e h
    refine (qztFit_put hG h).imp_left fun ⟨y, hy⟩ => ⟨rfl, y, ?_⟩
    rw [← fitqz_normq_left, e]
    exact hy
  have hB : ∀ {qa2r q2l q2r}, QuizTree.normq q2 = .askLR qa2r q2l q2r →
      G.QztFit x1 (QuizTree.put qa1 qa2r qa2 q1 q2r q2l t) →
      (isQuizR (.mk (.askR qa1 q1) (.askR qa2 q2)) = true ∧
        ∃ y, G.Fitqz y (.mk (.askR qa1 q1) (.askR qa2 q2))) ∨ G.QztFit x1 t := by
    intro qa2r q2l q2r e h
    refine (qztFit_put hG h).imp_left fun ⟨y, hy⟩ => ⟨rfl, G.face y, ?_⟩
    rw [← fitqz_normq_right, e, ← fitqz_swap hG]
    exact hy
  simp only [QuizTree.storeQz] at h
  revert h
  rcases e1 : QuizTree.normq q1 <;> rcases e2 : QuizTree.normq q2 <;> intro h <;>
    simp only at h <;>
    first
    | exact .inr h
    | exact hA e1 h
    | exact hB e2 h
    | (split_ifs at h
       · exact hA e1 h
       · exact hB e2 h)

/-- Gonthier's `qzt_fit_store_cf`. -/
lemma qztFit_storeCfQz (hG : G.PlainCubic) {x1 : G.Dart} {qz : Quiz} {sym : Bool}
    {t : QuizTree} (h : G.QztFit x1 (QuizTree.storeCfQz qz sym t)) :
    (isQuizR qz = true ∧ ((∃ y, G.Fitqz y qz) ∨ ∃ y : G.mirror.Dart, G.mirror.Fitqz y qz)) ∨
      G.QztFit x1 t := by
  rcases qztFit_storeQz hG h with ⟨hR, y, hy⟩ | h
  · exact .inl ⟨hR, .inl ⟨y, hy⟩⟩
  cases sym
  · rcases qztFit_storeQz hG h with ⟨hR, y, hy⟩ | h
    · have hR' := isQuizR_of_flipqz hR
      exact .inl ⟨hR', .inr ⟨G.face y, (fitqz_flipqz hG hR' y).1 hy⟩⟩
    · exact .inr h
  · exact .inr h

lemma not_qztFit_nil (x1 : G.Dart) : ¬ G.QztFit x1 .nil := by
  rintro ⟨-, -, -, h⟩
  simp only [QuizTree.get3, QuizTree.get1] at h
  exact h

lemma not_qztFit_empty (x1 : G.Dart) : ¬ G.QztFit x1 QuizTree.empty := by
  rintro ⟨-, -, -, h⟩
  revert h
  generalize qarityOfNat (G.arity x1) = a1
  generalize qarityOfNat (G.arity (G.node x1)) = a2
  generalize qarityOfNat (G.arity (G.node (G.node x1))) = a3
  cases a1 <;> cases a2 <;> cases a3 <;>
    simp [QuizTree.get3, QuizTree.get1, QuizTree.empty, QztFitl]

end Hypermap

open Hypermap in
/-- **Soundness of the quiz tree** (the configuration-independent part of Gonthier's
`qzt_fit_cfquiz`): in a plain cubic map, if the quiz tree of `cfs` fits at `x`, then the quiz of
some configuration `cf` of `cfs` has two `askR` questions and fits the map or its mirror image. -/
theorem exists_cfquiz_fit_of_qztFit {G : Hypermap} (hG : G.PlainCubic) {cfs : List Config}
    {x : G.Dart} (h : G.QztFit x (cfquizTree cfs)) :
    ∃ cf ∈ cfs, isQuizR (cfquiz cf) = true ∧
      ((∃ y : G.Dart, G.Fitqz y (cfquiz cf)) ∨
        ∃ y : G.mirror.Dart, G.mirror.Fitqz y (cfquiz cf)) := by
  suffices ∀ qt0, ¬ G.QztFit x qt0 → G.QztFit x (cfquizTreeRec qt0 cfs) →
      ∃ cf ∈ cfs, isQuizR (cfquiz cf) = true ∧
        ((∃ y : G.Dart, G.Fitqz y (cfquiz cf)) ∨
          ∃ y : G.mirror.Dart, G.mirror.Fitqz y (cfquiz cf)) from
    this _ (not_qztFit_empty x) h
  clear h
  induction cfs with
  | nil => intro qt0 h0 h; exact absurd h h0
  | cons cf cfs ih =>
    intro qt0 h0 h
    simp only [cfquizTreeRec] at h
    split at h
    case h_2 => exact absurd h (not_qztFit_nil x)
    rename_i hqt
    by_cases hf : G.QztFit x (QuizTree.storeCfQz (cfquiz cf) cf.sym qt0)
    · rcases qztFit_storeCfQz hG hf with hc | hc
      · exact ⟨cf, List.mem_cons_self .., hc⟩
      · exact absurd hc h0
    · rw [hqt] at hf
      obtain ⟨cf', hcf', hc⟩ := ih _ hf h
      exact ⟨cf', List.mem_cons_of_mem _ hcf', hc⟩

end MetaMathlibExt.FourColor
