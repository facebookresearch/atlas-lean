/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNumerationDumontThomasRepIffStrictMonoRange

/-!
# Tests for the characterization of Dumont–Thomas complement representations

Both directions of the characterization on the Fibonacci substitution
($0 \mapsto 01$, $1 \mapsto 0$) at period $2$: the forward direction yields order,
range and normalization facts, while the backward direction pins down the head digit
of positive, negative and unit representations. A constant map is not a representation
map, because it is not strictly increasing.
-/

namespace MathlibExtTest.Combinatorics.Words.DumontThomasNumerationDumontThomasRepIffStrictMonoRange

open MetaMathlibExt

private abbrev fibImage (a : Fin 2) : List (Fin 2) := if a = 0 then [0, 1] else [0]

-- Forward gives order, range membership and normalization.
example (u : ℤ → Fin 2) (hu : IsPeriodicPointWithGrowingSeed fibImage u 2)
    (f : ℤ → List ℕ) (H : ∀ n, IsDumontThomasRep fibImage u 2 n (f n)) :
    ComplementRadixLT (f (-1)) (f 1) ∧ f 0 = [0] ∧
      f 2 ∈ dumontThomasLanguage fibImage u 2 := by
  obtain ⟨hmono, hrange, hf0⟩ :=
    (dumontThomasRep_iff_strictMono_range fibImage u 2 hu f).mp H
  refine ⟨hmono _ _ (by omega), hf0, ?_⟩
  have hmem : f 2 ∈ Set.range f := ⟨2, rfl⟩
  rw [hrange] at hmem
  exact hmem

-- Backward determines the head digit of a positive representation.
example (u : ℤ → Fin 2) (hu : IsPeriodicPointWithGrowingSeed fibImage u 2)
    (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage fibImage u 2) (hf0 : f 0 = [0]) :
    ∃ d, f 1 = 0 :: d := by
  have h := (dumontThomasRep_iff_strictMono_range fibImage u 2 hu f).mpr
    ⟨hmono, hrange, hf0⟩ 1
  rcases h with (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨N, k, s, _, _, _, _, _, _, hw⟩ |
    ⟨N, _, _, hN, hn, _⟩)
  · exfalso; omega
  · exfalso; omega
  · exact ⟨_, hw⟩
  · exfalso; omega

-- Backward determines the head digit of a negative representation.
example (u : ℤ → Fin 2) (hu : IsPeriodicPointWithGrowingSeed fibImage u 2)
    (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage fibImage u 2) (hf0 : f 0 = [0]) :
    ∃ d, f (-2) = 1 :: d := by
  have h := (dumontThomasRep_iff_strictMono_range fibImage u 2 hu f).mpr
    ⟨hmono, hrange, hf0⟩ (-2)
  rcases h with (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨N, _, _, hN, hn, _⟩ |
    ⟨N, k, s, _, _, _, _, _, _, _, hw⟩)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨_, hw⟩

-- Backward determines the representation of minus one.
example (u : ℤ → Fin 2) (hu : IsPeriodicPointWithGrowingSeed fibImage u 2)
    (f : ℤ → List ℕ)
    (hmono : ∀ n n', n < n' → ComplementRadixLT (f n) (f n'))
    (hrange : Set.range f = dumontThomasLanguage fibImage u 2) (hf0 : f 0 = [0]) :
    f (-1) = [1] := by
  have h := (dumontThomasRep_iff_strictMono_range fibImage u 2 hu f).mpr
    ⟨hmono, hrange, hf0⟩ (-1)
  rcases h with (⟨h0, _⟩ | ⟨_, hw⟩ | ⟨N, _, _, hN, hn, _⟩ | ⟨N, _, _, hN, hn, _⟩)
  · exfalso; omega
  · exact hw
  · exfalso; omega
  · exfalso; omega

-- A constant map is not a representation function.
example (u : ℤ → Fin 2) (hu : IsPeriodicPointWithGrowingSeed fibImage u 2) :
    ¬ (∀ n, IsDumontThomasRep fibImage u 2 n ((fun _ => [0]) n)) := by
  intro H
  have h := (dumontThomasRep_iff_strictMono_range fibImage u 2 hu (fun _ => [0])).mp H
  have h01 := h.1 0 1 (by omega)
  change ComplementRadixLT [0] [0] at h01
  have hirr : ¬ ComplementRadixLT [0] [0] := by
    intro hcon
    simp only [ComplementRadixLT] at hcon
    rcases hcon with (⟨h1, _⟩ | ⟨_, _, hlt | ⟨_, hlex⟩⟩ | ⟨h1, _, _⟩)
    · simp at h1
    · simp at hlt
    · exact List.lex_irrefl (fun x => lt_irrefl x) _ hlex
    · simp at h1
  exact absurd h01 hirr

end MathlibExtTest.Combinatorics.Words.DumontThomasNumerationDumontThomasRepIffStrictMonoRange
