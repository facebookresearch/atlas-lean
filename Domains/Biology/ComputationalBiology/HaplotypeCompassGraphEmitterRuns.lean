/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitter

/-! # Executing embedded components of the graph-to-MWER emitter

The row and binary-natural components retain their actual statements and run bounds under
stack/label embeddings. The host's unrelated stacks are preserved.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

-- The row component executes unchanged at its finite copies of the main labels.
theorem embeds_row (p : Pattern) :
    Embeds rowEmbedding (rowLabel p) (EmitRow.prog p.same) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

-- The budget conversion uses the existing raw natural-number emitter.
theorem embeds_budget :
    Embeds unaryEmbedding (unaryLabel Lab.budget .finishSeparator) (UnaryNat.prog false) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

-- The width conversion uses the existing framed natural-number emitter.
theorem embeds_width :
    Embeds unaryEmbedding (unaryLabel Lab.width .done) (UnaryNat.prog true) prog := by
  intro l
  cases l <;> exact Or.inl rfl

/-- With unary width/endpoint counters, empty `T/A/B/C`, and an arbitrary initial state
and accumulator suffix, the embedded row goes from `.row p .copyL` to `.clear p .left`
in at most `3*left + 3*right + 6*width + 12` steps, finishes with state `false`, and changes
only `Z`. Every other main stack is unchanged. This is not the full emitter's run bound. -/
theorem run_row (p : Pattern) (width left right : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hW : S .W = cnt true width) (hL : S .L = cnt true left)
    (hR : S .R = cnt true right) (hT : S .T = [])
    (hA : S .A = []) (hB : S .B = []) (hC : S .C = []) :
    RunLe prog (3 * left + 3 * right + 6 * width + 12) ⟨some (.row p .copyL), v, S⟩
      ⟨some (.clear p .left), false,
        update S .Z ((EmitRow.rowChunk width ⟨left, right, p.same⟩).reverse ++ S .Z)⟩ := by
  let R : ∀ k, List (EmitRow.Γ k)
    | .W => S .W | .L => S .L | .R => S .R | .T => S .T
    | .A => S .A | .B => S .B | .C => S .C | .Z => S .Z
  have ha : Agree rowEmbedding R S := by
    intro k
    cases k <;> exact (List.map_id _).symm
  have rr := EmitRow.run p.same width left right v R
    (by exact hW) (by exact hL) (by exact hR) (by exact hT)
    (by exact hA) (by exact hB) (by exact hC)
  obtain ⟨T, rt, ht, hf⟩ := runLe_embed (rowLabel p) (embeds_row p) rr ha
  have he : T = update S .Z
      ((EmitRow.rowChunk width ⟨left, right, p.same⟩).reverse ++ S .Z) := by
    funext k
    cases k
    case W =>
      have hh := ht EmitRow.K.W
      change T .W = List.map id (S .W) at hh
      exact hh.trans (List.map_id _)
    case L =>
      have hh := ht EmitRow.K.L
      change T .L = List.map id (S .L) at hh
      exact hh.trans (List.map_id _)
    case R =>
      have hh := ht EmitRow.K.R
      change T .R = List.map id (S .R) at hh
      exact hh.trans (List.map_id _)
    case T =>
      have hh := ht EmitRow.K.T
      change T .T = List.map id (S .T) at hh
      exact hh.trans (List.map_id _)
    case A =>
      have hh := ht EmitRow.K.A
      change T .A = List.map id (S .A) at hh
      exact hh.trans (List.map_id _)
    case B =>
      have hh := ht EmitRow.K.B
      change T .B = List.map id (S .B) at hh
      exact hh.trans (List.map_id _)
    case C =>
      have hh := ht EmitRow.K.C
      change T .C = List.map id (S .C) at hh
      exact hh.trans (List.map_id _)
    case Z =>
      have hh := ht EmitRow.K.Z
      change T .Z = List.map id
        ((EmitRow.rowChunk width ⟨left, right, p.same⟩).reverse ++ S .Z) at hh
      exact hh.trans (List.map_id _)
    all_goals
      rw [hf _ (by intro j; cases j <;> simp [rowEmbedding, rowKey])]
      rfl
  rw [he] at rt
  simpa only [rowLabel] using rt

-- The next endpoint-clearing label is finite, independently of counter contents.
def afterClear (p : Pattern) : Side → Lab
  | .left => .clear p .right
  | .right => afterPattern p

-- Clearing an endpoint takes one step per unary unit and one empty-counter exit.
theorem run_clear (p : Pattern) (s : Side) (n : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hS : S s.key = cnt s.unit n) :
    Run prog (n + 1) ⟨some (.clear p s), v, S⟩
      ⟨some (afterClear p s), false, update S s.key []⟩ := by
  have hp : prog (.clear p s) = xfer s.key [] (.clear p s) (afterClear p s) := by
    cases s <;> rfl
  have hr := xfer_run hp (by simp) (by simp) s.unit n v S hS
  have he : addU ([] : List (Σ k, Γ k)) n (update S s.key []) = update S s.key [] := by
    funext k
    simp [addU]
  rw [he] at hr
  exact hr

-- Endpoint bases are copied and restored, using only the main transfer scratch stack.
theorem run_copy (p : Pattern) (s : Side) (n : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k))
    (ho : S (p.endpoint s).origin.key = cnt (p.endpoint s).origin.unit n)
    (hs : S s.key = []) (ht : S .T = []) :
    Run prog (2 * n + 2) ⟨some (.prepare p s .copy), v, S⟩
      ⟨some (.prepare p s .offset), false, update S s.key (cnt s.unit n)⟩ := by
  have h1 : prog (.prepare p s .copy) =
      xfer (p.endpoint s).origin.key [⟨s.key, s.unit⟩, ⟨.T, true⟩]
        (.prepare p s .copy) (.prepare p s .restore) := rfl
  have h2 : prog (.prepare p s .restore) =
      xfer .T [⟨(p.endpoint s).origin.key, (p.endpoint s).origin.unit⟩]
        (.prepare p s .restore) (.prepare p s .offset) := rfl
  have hosc : (p.endpoint s).origin.key ≠ s.key := by
    cases (p.endpoint s).origin <;> cases s <;> decide
  have host : (p.endpoint s).origin.key ≠ K.T := by
    cases (p.endpoint s).origin <;> decide
  have hst : s.key ≠ K.T := by cases s <;> decide
  have hr := copy_run h1 h2 hosc host hst n 0 v S ho hs ht
  exact hr

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
