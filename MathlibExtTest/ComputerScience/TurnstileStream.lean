/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TurnstileStream

@[expose] public section

open MathlibExt.Probability.Streaming

namespace MathlibExtTest.ComputerScience.TurnstileStream

/-! ## A non-degenerate instance: the stream `0, 1, 0` over `Fin 3`

Each update inserts `+1`, so the frequency vector is `![2, 1, 0]`: a repeated element, a
singleton, and an absent coordinate. The support size is `F₀ = 2` and the moment is
`Fₚ = 2 ^ p + 1 ^ p + 0 ^ p = 2 ^ p + 1` for `p > 0`. -/

/-- The test stream over `Fin 3`: elements `0, 1, 0`, each inserted once. -/
def testStream : List (Fin 3 × ℤ) :=
  [((0 : Fin 3), (1 : ℤ)), ((1 : Fin 3), (1 : ℤ)), ((0 : Fin 3), (1 : ℤ))]

theorem testStream_map : testStream.map Prod.fst = [0, 1, 0] := rfl

theorem testStream_insertionOnly : IsInsertionOnly testStream := by
  simp only [IsInsertionOnly]
  decide

theorem testStream_freq_zero : AMS.freq (testStream.map Prod.fst) 0 = 2 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 0 = 2 := by decide
  simp [AMS.freq, testStream_map, hcount]

theorem testStream_freq_one : AMS.freq (testStream.map Prod.fst) 1 = 1 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 1 = 1 := by decide
  simp [AMS.freq, testStream_map, hcount]

theorem testStream_freq_two : AMS.freq (testStream.map Prod.fst) 2 = 0 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 2 = 0 := by decide
  simp [AMS.freq, testStream_map, hcount]

-- A repeated element: the `0`-th coordinate is `2`.
example {p : ℝ} (hp : 0 < p) : (frequencyVector testStream 0 : ℝ) = 2 := by
  have h1 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).1 0
  rwa [testStream_freq_zero] at h1

-- An absent element: the `2`-nd coordinate is `0`.
example {p : ℝ} (hp : 0 < p) : frequencyVector testStream 2 = 0 := by
  have h1 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).1 2
  rw [testStream_freq_two] at h1
  exact_mod_cast h1

-- The support size is `F₀ = 2`, the number of distinct elements.
example {p : ℝ} (hp : 0 < p) : supportSize (frequencyVector testStream) = 2 := by
  have h2 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).2.1
  have hcard : (testStream.map Prod.fst).toFinset.card = 2 := by
    rw [testStream_map]
    decide
  rwa [hcard] at h2

-- The moment is `Fₚ = 2 ^ p + 1 ^ p + 0 ^ p = 2 ^ p + 1` for `p > 0`.
example {p : ℝ} (hp : 0 < p) : momentPow (frequencyVector testStream) p = 2 ^ p + 1 := by
  have h3 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).2.2
  rw [h3, Fin.sum_univ_three, testStream_freq_zero, testStream_freq_one, testStream_freq_two,
    Real.one_rpow, Real.zero_rpow (ne_of_gt hp), add_zero]

end MathlibExtTest.ComputerScience.TurnstileStream
