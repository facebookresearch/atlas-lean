/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.UnaryPolynomialRange
import Mathlib.Tactic.ComputeDegree

open Cslib.Decidability (unaryLang)
open Cslib.Language Polynomial

-- A strictly increasing sequence with unbounded successive differences.
example {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ B, ∃ n, B < f (n + 1) - f n) :
    ¬(unaryLang (Set.range f)).IsRegular := by
  apply not_isRegular_unaryLang_range_of_unbounded_gaps hf.monotone
  intro B
  obtain ⟨n, hn⟩ := h B
  exact ⟨n, by omega⟩

-- Erickson's cubic example (part (b)), including the empty word at n = 0.
example : ¬(unaryLang (Set.range fun n : ℕ ↦ n ^ 3)).IsRegular := by
  have heval : (X ^ 3 : Polynomial ℕ).eval = fun n ↦ n ^ 3 := by funext n; simp
  rw [← heval]
  exact not_isRegular_unaryLang_range_eval _ (by simp)

example : [] ∈ unaryLang (Set.range fun n : ℕ ↦ n ^ 3) := ⟨0, rfl⟩

-- A nonmonic quadratic with a linear term and a nonzero constant term.
example : ¬(unaryLang (Set.range fun n : ℕ ↦ 3 * n ^ 2 + n + 5)).IsRegular := by
  let P : Polynomial ℕ := C 3 * X ^ 2 + X + C 5
  have heval : P.eval = fun n ↦ 3 * n ^ 2 + n + 5 := by funext n; simp [P]
  rw [← heval]
  have hd : P.natDegree = 2 := by dsimp [P]; compute_degree!
  exact not_isRegular_unaryLang_range_eval P hd.ge

example : [] ∉ unaryLang (Set.range fun n : ℕ ↦ 3 * n ^ 2 + n + 5) := by
  rintro ⟨n, hn⟩
  simp at hn
