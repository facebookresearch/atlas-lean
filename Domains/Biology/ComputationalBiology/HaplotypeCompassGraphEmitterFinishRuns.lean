/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterEdgeRuns

/-! # Main-emitter natural-number conversion

The raw and framed converters execute the existing finite unary-natural components through
alphabet-preserving stack embeddings. These are host runs, not time annotations.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

/-- Restrict a main configuration to the exact fifteen stacks of the unary converter. -/
def converterStacks (S : ∀ k, List (Γ k)) : ∀ k, List (EmitSS.Γ k)
  | .X => S .X | .O => S .O
  | .A => S (.un .A) | .H => S (.un .H)
  | .N => S (.un .N) | .M => S (.un .M) | .C => S (.un .C)
  | .S1 => S (.un .S1) | .S2 => S (.un .S2)
  | .Y => S (.un .Y) | .Z => S (.un .Z) | .T => S (.un .T)
  | .L => S (.un .L) | .R => S (.un .R) | .Rt => S (.un .Rt)

private theorem agree_converter (S : ∀ k, List (Γ k)) :
    Agree unaryEmbedding (converterStacks S) S := by
  intro k
  cases k <;> exact (List.map_id _).symm

-- The framed converter reaches the real main halt label with canonical width output.
theorem run_width_converter (n : ℕ) (out : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hA : S (.un .A) = cnt EmitSS.U n) (hH : S (.un .H) = [])
    (hT : S (.un .T) = []) (hO : S .O = out) :
    ∃ T, RunLe prog (708 * n + 304) ⟨some (.width (.emit .hv)), v, S⟩
      ⟨some .done, false, T⟩ ∧
      T .O = delimit (Computability.encodeNat n) ++ out ∧
      T (.un .A) = [] ∧ T (.un .H) = [] ∧ T (.un .T) = [] ∧
      Frame unaryEmbedding S T := by
  let R := converterStacks S
  obtain ⟨U, ru, huo, hua, huh, hut, _⟩ :=
    UnaryNat.run_framed n out v R hA hH hT hO
  obtain ⟨T, rt, ha, hf⟩ := runLe_embed (unaryLabel Lab.width .done) embeds_width ru
    (agree_converter S)
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, hf⟩
  · exact rt
  · have hh := ha EmitSS.K.O
    change T .O = List.map id (U .O) at hh
    exact (hh.trans (List.map_id _)).trans huo
  · have hh := ha EmitSS.K.A
    change T (.un .A) = List.map id (U .A) at hh
    exact (hh.trans (List.map_id _)).trans hua
  · have hh := ha EmitSS.K.H
    change T (.un .H) = List.map id (U .H) at hh
    exact (hh.trans (List.map_id _)).trans huh
  · have hh := ha EmitSS.K.T
    change T (.un .T) = List.map id (U .T) at hh
    exact (hh.trans (List.map_id _)).trans hut

-- The raw converter preserves the input/output framing and returns to the separator phase.
theorem run_budget_converter (n : ℕ) (out : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hA : S (.un .A) = cnt EmitSS.U n) (hH : S (.un .H) = [])
    (hT : S (.un .T) = []) (hO : S .O = out) (hX : S .X = []) :
    ∃ w T, RunLe prog (710 * n + 306) ⟨some (.budget (.emit .hv)), v, S⟩
      ⟨some .finishSeparator, w, T⟩ ∧
      T .O = Computability.encodeNat n ++ out ∧
      T (.un .A) = [] ∧ T (.un .H) = [] ∧ T (.un .T) = [] ∧ T .X = [] ∧
      Frame unaryEmbedding S T := by
  let R := converterStacks S
  obtain ⟨w, U, ru, huo, hua, huh, hut, hux, _⟩ :=
    UnaryNat.run_raw n out v R hA hH hT hO hX
  obtain ⟨T, rt, ha, hf⟩ := runLe_embed (unaryLabel Lab.budget .finishSeparator) embeds_budget ru
    (agree_converter S)
  refine ⟨w, T, ?_, ?_, ?_, ?_, ?_, ?_, hf⟩
  · exact rt
  · have hh := ha EmitSS.K.O
    change T .O = List.map id (U .O) at hh
    exact (hh.trans (List.map_id _)).trans huo
  · have hh := ha EmitSS.K.A
    change T (.un .A) = List.map id (U .A) at hh
    exact (hh.trans (List.map_id _)).trans hua
  · have hh := ha EmitSS.K.H
    change T (.un .H) = List.map id (U .H) at hh
    exact (hh.trans (List.map_id _)).trans huh
  · have hh := ha EmitSS.K.T
    change T (.un .T) = List.map id (U .T) at hh
    exact (hh.trans (List.map_id _)).trans hut
  · have hh := ha EmitSS.K.X
    change T .X = List.map id (U .X) at hh
    exact (hh.trans (List.map_id _)).trans hux

-- Reversing the physical row accumulator takes exactly one transition per bit plus one.
theorem run_finish_rows (bits out : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hZ : S .Z = bits.reverse) (hO : S .O = out) :
    ∃ w T, Run prog (bits.length + 1) ⟨some .finishRows, v, S⟩
      ⟨some .finishWidth, w, T⟩ ∧ T .Z = [] ∧ T .O = bits ++ out ∧
      ∀ k, k ≠ .Z → k ≠ .O → T k = S k := by
  obtain ⟨w, T, rt, hz, ho, hf⟩ := moveB_run (M := prog) (self := .finishRows) rfl
    (by decide) bits.reverse bits.reverse [] v S (by simpa using hZ) rfl rfl
  refine ⟨w, T, ?_, hz, ?_, hf⟩
  · simpa only [List.length_reverse] using rt
  · simpa only [List.map_id, List.reverse_reverse, hO] using ho

-- The output separator is one actual push, above the raw budget's old suffix.
theorem run_finish_separator (v : Bool) (S : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some .finishSeparator, v, S⟩
      ⟨some .finishRows, v, update S .O (false :: S .O)⟩ := by
  apply Run.single
  rfl

-- Moving the width unary counter into the converter clears W and leaves output untouched.
theorem run_finish_width (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hW : S .W = cnt true n) (hA : S (.un .A) = []) :
    Run prog (n + 1) ⟨some .finishWidth, v, S⟩
      ⟨some (.width (.emit .hv)), false,
        update (update S .W []) (.un .A) (cnt EmitSS.U n)⟩ := by
  have hp : prog .finishWidth = xfer .W [⟨.un .A, EmitSS.U⟩]
      .finishWidth (.width (.emit .hv)) := rfl
  have hr := xfer_run hp (by simp [List.NodupKeys]) (by simp) true n v S hW
  have he : addU [(⟨.un .A, EmitSS.U⟩ : Σ k, Γ k)] n (update S .W []) =
      update (update S .W []) (.un .A) (cnt EmitSS.U n) := by
    funext k
    by_cases hk : k = K.un EmitSS.K.A
    · subst k
      rw [addU_single_self]
      simp [hA]
    · rw [addU_single_ne _ _ _ hk, update_of_ne hk]
  rw [he] at hr
  exact hr

-- Moving the budget unary counter starts the raw converter without touching row output.
theorem run_finish_budget (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hK : S .Kb = cnt true n) (hA : S (.un .A) = []) :
    Run prog (n + 1) ⟨some .finishBudget, v, S⟩
      ⟨some (.budget (.emit .hv)), false,
        update (update S .Kb []) (.un .A) (cnt EmitSS.U n)⟩ := by
  have hp : prog .finishBudget = xfer .Kb [⟨.un .A, EmitSS.U⟩]
      .finishBudget (.budget (.emit .hv)) := rfl
  have hr := xfer_run hp (by simp [List.NodupKeys]) (by simp) true n v S hK
  have he : addU [(⟨.un .A, EmitSS.U⟩ : Σ k, Γ k)] n (update S .Kb []) =
      update (update S .Kb []) (.un .A) (cnt EmitSS.U n) := by
    funext k
    by_cases hk : k = K.un EmitSS.K.A
    · subst k
      rw [addU_single_self]
      simp [hA]
    · rw [addU_single_ne _ _ _ hk, update_of_ne hk]
  rw [he] at hr
  exact hr

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
