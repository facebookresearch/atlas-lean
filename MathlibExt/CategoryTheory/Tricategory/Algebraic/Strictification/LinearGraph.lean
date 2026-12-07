/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Combinatorics.Quiver.PathCancellationTransport
public import MathlibExt.Combinatorics.Quiver.PathMapLength
public import Mathlib.Data.Fin.Basic

/-!
# The original finite linear graphs used for association choices

The graph `[n]` has `n + 1` vertices and exactly the `n` consecutive directed
arrows. Its category-enriched form, with empty categories of generating
2-cells, and its free local bicategory input are provided by the companion
free-association construction. No strict universal extension is constructed
in this module.

Vertex types are fresh synonyms so that the generating-arrow quiver does
not compete with the quiver of the free tricategory. A labeled diagram
retains its actual objects and arrows, including the empty and singleton
cases. Its path is the given arrows in their original order.
-/

@[expose] public section

namespace CategoryTheory.Gurski.StringStrictification.LinearGraph

open Quiver

universe u v

/-- The fresh vertex carrier of the original linear graph with `n` arrows. -/
def Vertex (n : Nat) : Type := Fin (n + 1)

namespace Vertex

variable {n : Nat}

/-- The original finite position of a vertex. -/
def position (a : Vertex n) : Fin (n + 1) := a

/-- A finite position as a vertex of the generating graph. -/
def ofPosition (a : Fin (n + 1)) : Vertex n := a

@[simp] theorem position_ofPosition (a : Fin (n + 1)) :
    position (ofPosition a) = a := rfl

@[simp] theorem ofPosition_position (a : Vertex n) :
    ofPosition (position a) = a := rfl

/-- The initial boundary of the linear string. -/
def initial (n : Nat) : Vertex n := ofPosition 0

/-- The final boundary of the linear string. -/
def final (n : Nat) : Vertex n := ofPosition (Fin.last n)

/-- The old vertices as vertices of the graph with one final arrow added. -/
def embed (a : Vertex n) : Vertex (n + 1) := ofPosition a.position.castSucc

@[simp] theorem position_embed (a : Vertex n) :
    (embed a).position = a.position.castSucc := rfl

@[simp] theorem embed_initial (n : Nat) : embed (initial n) = initial (n + 1) := rfl

@[simp] theorem position_initial (n : Nat) : (initial n).position.val = 0 := rfl

@[simp] theorem position_final (n : Nat) : (final n).position.val = n := rfl

end Vertex

/-- A consecutive generating arrow, with its original position and exact endpoints. -/
structure Step {n : Nat} (a b : Vertex n) where
  /-- Which of the original `n` arrows this is. -/
  index : Fin n
  /-- Its initial position is exactly the given source vertex. -/
  source_eq : Vertex.ofPosition index.castSucc = a
  /-- Its final position is exactly the given target vertex. -/
  target_eq : Vertex.ofPosition index.succ = b

namespace Step

variable {n : Nat} {a b : Vertex n}

/-- The specified arrow at each of the original positions. -/
def ofIndex (i : Fin n) : Step (Vertex.ofPosition i.castSucc) (Vertex.ofPosition i.succ) :=
  ⟨i, rfl, rfl⟩

/-- The index of a consecutive arrow is determined by its source position. -/
theorem index_val (e : Step a b) : e.index.val = a.position.val := by
  exact congrArg (fun z : Vertex n => z.position.val) e.source_eq

/-- Every generating arrow advances by exactly one original position. -/
theorem progress (e : Step a b) : a.position.val + 1 = b.position.val := by
  calc
    _ = e.index.val + 1 := congrArg (fun k => k + 1) e.index_val.symm
    _ = _ := congrArg (fun z : Vertex n => z.position.val) e.target_eq

/-- There is only the original single arrow at each pair of successive endpoints. -/
instance : Subsingleton (Step a b) where
  allEq e f := by
    obtain ⟨i, hi, ki⟩ := e
    obtain ⟨j, hj, kj⟩ := f
    have h : i = j := Fin.ext (by
      have hpos := congrArg (fun z : Vertex n => z.position.val) (hi.trans hj.symm)
      exact hpos)
    subst j
    rfl

/-- The total set of generating arrows is exactly the original `n` positions. -/
def totalEquiv (n : Nat) : (Σ a : Vertex n, Σ b : Vertex n, Step a b) ≃ Fin n where
  toFun e := e.2.2.index
  invFun i := ⟨Vertex.ofPosition i.castSucc, Vertex.ofPosition i.succ, ofIndex i⟩
  left_inv := by
    rintro ⟨a, b, i, hi, ki⟩
    subst a
    subst b
    rfl
  right_inv _ := rfl

/-- Extending the line leaves every original generating arrow present. -/
def embed (e : Step a b) : Step (Vertex.embed a) (Vertex.embed b) where
  index := e.index.castSucc
  source_eq := congrArg Vertex.embed e.source_eq
  target_eq := congrArg Vertex.embed e.target_eq

@[simp] theorem embed_index (e : Step a b) : e.embed.index = e.index.castSucc := rfl

/-- The empty linear graph has no generating arrows. -/
theorem no_step_zero {a b : Vertex 0} (e : Step a b) : False := Fin.elim0 e.index

/-- No original arrow enters the initial boundary. -/
theorem no_step_to_initial (e : Step a (Vertex.initial n)) : False := by
  have h := e.progress
  simp only [Vertex.position_initial] at h
  exact Nat.succ_ne_zero _ h

/-- No original arrow leaves the final boundary. -/
theorem no_step_from_final (e : Step (Vertex.final n) b) : False := by
  have h := e.progress
  simp only [Vertex.position_final] at h
  exact (Nat.ne_of_lt b.position.isLt) h.symm

end Step

/-- The generating-arrow quiver is installed only on its fresh vertex carrier. -/
instance quiver (n : Nat) : Quiver (Vertex n) := ⟨Step⟩

/-- The generating graphs embed when a final arrow is added. -/
def embedding (n : Nat) : Prefunctor (Vertex n) (Vertex (n + 1)) where
  obj := Vertex.embed
  map := Step.embed

/-- The original linear string uses each consecutive generating arrow in order. -/
def line : (n : Nat) → Path (Vertex.initial n) (Vertex.final n)
  | 0 => Path.nil
  | n + 1 =>
      ((embedding n).mapPath (line n)).cons (Step.ofIndex (Fin.last n))

@[simp] theorem line_zero : line 0 = Path.nil := rfl

/-- The singleton linear string is exactly its one generating arrow. -/
theorem line_one : line 1 = Quiver.Hom.toPath (V := Vertex 1)
    (Step.ofIndex (0 : Fin 1)) := rfl

/-- The original linear string has exactly `n` arrows. -/
@[simp] theorem length_line (n : Nat) : (line n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg (fun k => k + 1) ((Path.mapPath_length (embedding n) (line n)).trans ih)

/-- Every path in the original line advances by exactly its length. -/
theorem path_progress {n : Nat} {a b : Vertex n} (p : Path a b) :
    a.position.val + p.length = b.position.val := by
  induction p with
  | nil => exact Nat.add_zero _
  | cons p e ih =>
    calc
      _ = (a.position.val + p.length) + 1 := (Nat.add_assoc _ _ _).symm
      _ = _ := congrArg (fun k => k + 1) ih
      _ = _ := e.progress

/-- A labeling retains the actual object and arrow at every original position. -/
structure Diagram (B : Type u) [Quiver.{v} B] (n : Nat) where
  /-- All original objects, including both boundaries. -/
  point : Vertex n → B
  /-- Each of the original `n` arrows, in order. -/
  arrow (i : Fin n) : point (Vertex.ofPosition i.castSucc) ⟶
    point (Vertex.ofPosition i.succ)

namespace Diagram

variable {B : Type u} [Quiver.{v} B] {n : Nat}

/-- The actual map of the generating directed graph induced by a diagram. -/
def label (D : Diagram B n) : Prefunctor (Vertex n) B where
  obj := D.point
  map := by
    rintro a b ⟨i, hi, ki⟩
    subst a
    subst b
    exact D.arrow i

@[simp] theorem label_obj (D : Diagram B n) (a : Vertex n) :
    D.label.obj a = D.point a := rfl

/-- Every labeled generating arrow is the supplied original arrow. -/
@[simp] theorem label_step (D : Diagram B n) (i : Fin n) :
    D.label.map (Step.ofIndex i) = D.arrow i := rfl

/-- A map of linear quivers determines a diagram without changing any arrow. -/
def ofLabel (F : Prefunctor (Vertex n) B) : Diagram B n where
  point := F.obj
  arrow i := F.map (Step.ofIndex i)

theorem label_ofLabel_obj (F : Prefunctor (Vertex n) B) (a : Vertex n) :
    (ofLabel F).label.obj a = F.obj a := rfl

@[simp] theorem label_ofLabel_map (F : Prefunctor (Vertex n) B) {a b : Vertex n}
    (e : a ⟶ b) : (ofLabel F).label.map e = F.map e := by
  obtain ⟨i, hi, ki⟩ := e
  subst a
  subst b
  rfl

/-- The composable original arrows of the diagram, as the existing path carrier. -/
def word (D : Diagram B n) : Path (D.point (Vertex.initial n)) (D.point (Vertex.final n)) :=
  D.label.mapPath (line n)

/-- Diagram evaluation does not omit any original arrow. -/
@[simp] theorem word_length (D : Diagram B n) : D.word.length = n := by
  exact (Path.mapPath_length D.label (line n)).trans (length_line n)

/-- The unique empty string at a supplied object. -/
def empty (a : B) : Diagram B 0 where
  point _ := a
  arrow i := Fin.elim0 i

@[simp] theorem word_empty (a : B) : (empty a).word = Path.nil := rfl

/-- The single original arrow, with its two actual objects. -/
def singleton {a b : B} (f : a ⟶ b) : Diagram B 1 where
  point p := Fin.lastCases b (fun _ => a) p.position
  arrow i := by
    have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    change Fin.lastCases (motive := fun _ : Fin 2 => B) b (fun _ : Fin 1 => a)
        (Fin.castSucc (0 : Fin 1)) ⟶
      Fin.lastCases (motive := fun _ : Fin 2 => B) b (fun _ : Fin 1 => a) (Fin.last 1)
    simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using f

@[simp] theorem singleton_initial {a b : B} (f : a ⟶ b) :
    (singleton f).point (Vertex.initial 1) = a := rfl

@[simp] theorem singleton_final {a b : B} (f : a ⟶ b) :
    (singleton f).point (Vertex.final 1) = b := rfl

/-- The singleton diagram's original generating arrow is unchanged. -/
theorem singleton_arrow {a b : B} (f : a ⟶ b) : (singleton f).arrow 0 = f := rfl

@[simp] theorem word_singleton {a b : B} (f : a ⟶ b) :
    (singleton f).word = f.toPath := rfl

/-- Add one final original arrow while retaining every preceding object and arrow. -/
def snoc (D : Diagram B n) {b : B} (f : D.point (Vertex.final n) ⟶ b) :
    Diagram B (n + 1) where
  point p := Fin.lastCases b (fun i => D.point (Vertex.ofPosition i)) p.position
  arrow i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
          (fun i => D.point (Vertex.ofPosition i)) (Fin.last n).castSucc ⟶
        Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
          (fun i => D.point (Vertex.ofPosition i)) (Fin.last (n + 1))
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last, Vertex.final] using f
    · change Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
          (fun i => D.point (Vertex.ofPosition i)) j.castSucc.castSucc ⟶
        Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
          (fun i => D.point (Vertex.ofPosition i)) j.castSucc.succ
      simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using D.arrow j

/-- Every old object is retained literally by the diagram extension. -/
@[simp] theorem snoc_point_embed (D : Diagram B n) {b : B}
    (f : D.point (Vertex.final n) ⟶ b) (a : Vertex n) :
    (D.snoc f).point (Vertex.embed a) = D.point a := by
  change Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
    (fun i => D.point (Vertex.ofPosition i)) a.position.castSucc = D.point a
  exact Fin.lastCases_castSucc a.position

/-- The final object is the actual target of the newly added arrow. -/
@[simp] theorem snoc_point_final (D : Diagram B n) {b : B}
    (f : D.point (Vertex.final n) ⟶ b) :
    (D.snoc f).point (Vertex.final (n + 1)) = b := by
  change Fin.lastCases (motive := fun _ : Fin (n + 2) => B) b
    (fun i => D.point (Vertex.ofPosition i)) (Fin.last (n + 1)) = b
  exact Fin.lastCases_last

/-- Both dependent endpoint readbacks use the unchanged old initial boundary. -/
@[simp] theorem snoc_point_initial (D : Diagram B n) {b : B}
    (f : D.point (Vertex.final n) ⟶ b) :
    (D.snoc f).point (Vertex.initial (n + 1)) = D.point (Vertex.initial n) := by
  rw [← Vertex.embed_initial]
  exact snoc_point_embed D f _

private theorem path_nil_heq {a b : B} (h : a = b) :
    HEq (Path.nil : Path a a) (Path.nil : Path b b) := by
  subst b
  rfl

/-- Extending a labeled line retains each original generating arrow at its exact endpoints. -/
theorem snoc_label_embed (D : Diagram B n) {c : B}
    (f : D.point (Vertex.final n) ⟶ c) {a b : Vertex n} (e : a ⟶ b) :
    HEq ((D.snoc f).label.map e.embed) (D.label.map e) := by
  obtain ⟨i, hi, ki⟩ := e
  subst a
  subst b
  change HEq ((D.snoc f).arrow i.castSucc) (D.arrow i)
  simp only [snoc, Fin.lastCases_castSucc, Fin.succ_castSucc]
  exact _root_.cast_heq _ (D.arrow i)

/-- Every original path is retained by extension of its labeled linear graph. -/
theorem snoc_mapPath (D : Diagram B n) {c : B}
    (f : D.point (Vertex.final n) ⟶ c) {a b : Vertex n} (p : Path a b) :
    HEq ((D.snoc f).label.mapPath ((embedding n).mapPath p)) (D.label.mapPath p) := by
  induction p with
  | nil => exact path_nil_heq (snoc_point_embed D f a)
  | cons p e ih =>
    change HEq
      (((D.snoc f).label.mapPath ((embedding n).mapPath p)).cons
        ((D.snoc f).label.map e.embed))
      ((D.label.mapPath p).cons (D.label.map e))
    exact Quiver.Path.cons_heq (snoc_point_embed D f a) (snoc_point_embed D f _)
      (snoc_point_embed D f _) ih (snoc_label_embed D f e)

/-- The word of an extended diagram is precisely the previous word and the supplied final arrow. -/
theorem word_snoc_heq (D : Diagram B n) {b : B}
    (f : D.point (Vertex.final n) ⟶ b) : HEq (D.snoc f).word (D.word.cons f) := by
  have hp := snoc_mapPath D f (line n)
  have hf : HEq ((D.snoc f).label.map (Step.ofIndex (Fin.last n))) f := by
    change HEq ((D.snoc f).arrow (Fin.last n)) f
    simp only [snoc, Fin.lastCases_last]
    exact _root_.cast_heq _ f
  change HEq
    (((D.snoc f).label.mapPath ((embedding n).mapPath (line n))).cons
      ((D.snoc f).label.map (Step.ofIndex (Fin.last n)))) (D.word.cons f)
  exact Quiver.Path.cons_heq (snoc_point_initial D f) (snoc_point_embed D f (Vertex.final n))
    (snoc_point_final D f) hp hf

/-- An original path together with its actual finite linear presentation. -/
structure WordPresentation {a b : B} (p : Path a b) where
  /-- The original labeled objects and arrows. -/
  diagram : Diagram B p.length
  /-- The initial boundary is exactly the original source. -/
  source_eq : diagram.point (Vertex.initial p.length) = a
  /-- The final boundary is exactly the original target. -/
  target_eq : diagram.point (Vertex.final p.length) = b
  /-- The labeled linear word is the original path, at its actual dependent endpoints. -/
  word_heq : HEq diagram.word p

/-- Construct a finite linear presentation of every original path by its existing path recursion. -/
def ofWord : ∀ {a b : B} (p : Path a b), WordPresentation p
  | a, _, .nil => ⟨empty a, rfl, rfl, HEq.rfl⟩
  | _, c, .cons p e =>
      let P := ofWord p
      let f := P.target_eq.symm ▸ e
      { diagram := P.diagram.snoc f
        source_eq := (snoc_point_initial P.diagram f).trans P.source_eq
        target_eq := snoc_point_final P.diagram f
        word_heq := (word_snoc_heq P.diagram f).trans
          (Quiver.Path.cons_heq P.source_eq P.target_eq rfl P.word_heq
            (_root_.eqRec_heq (φ := fun z : B => z ⟶ c) P.target_eq.symm e)) }

/-- The empty presentation has the original single object and no arrows. -/
@[simp] theorem ofWord_nil (a : B) : (ofWord (Path.nil : Path a a)).diagram = empty a := by
  rw [ofWord]

/-- The full construction retains the exact supplied final arrow at each recursive step. -/
theorem ofWord_cons {a b c : B} (p : Path a b) (e : b ⟶ c) :
    (ofWord (p.cons e)).diagram =
      (ofWord p).diagram.snoc ((ofWord p).target_eq.symm ▸ e) := by
  rw [ofWord]

/-- No finite presentation changes the original source object. -/
theorem ofWord_source {a b : B} (p : Path a b) :
    (ofWord p).diagram.point (Vertex.initial p.length) = a := (ofWord p).source_eq

/-- No finite presentation changes the original target object. -/
theorem ofWord_target {a b : B} (p : Path a b) :
    (ofWord p).diagram.point (Vertex.final p.length) = b := (ofWord p).target_eq

/-- The linearized input is exactly the original string, including the empty case. -/
theorem ofWord_readback {a b : B} (p : Path a b) : HEq (ofWord p).diagram.word p :=
  (ofWord p).word_heq

end Diagram

end CategoryTheory.Gurski.StringStrictification.LinearGraph

#print axioms CategoryTheory.Gurski.StringStrictification.LinearGraph.Step.totalEquiv
#print axioms CategoryTheory.Gurski.StringStrictification.LinearGraph.length_line
#print axioms CategoryTheory.Gurski.StringStrictification.LinearGraph.Diagram.word_length
#print axioms CategoryTheory.Gurski.StringStrictification.LinearGraph.Diagram.ofWord_readback
