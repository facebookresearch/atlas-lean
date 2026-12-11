/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Closed walks and normalized trace moments

A closed walk of length `k` is a map `w : Fin k → ℕ`; its step `t` goes from `w t` to
`w (t + 1)`, indices taken modulo `k`. This file defines the edges a closed walk traverses, how
often it traverses each of them, the vertices it visits, and the normalized trace moment
`n⁻¹ n^{-k/2} ∑_w ∏_t X (e_t)` of an array `X`, where `w` ranges over the closed walks of length
`k` on `{0, …, n - 1}` and `e_t` is the edge of step `t`, written with its smaller end first. For
`k ≥ 1` this is the `k`-th moment of the empirical spectral measure of the normalized Wigner matrix
`W_n / √n` of `X` (Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, §2.1.1;
Tao, *Topics in Random Matrix Theory*, §2.3.4).
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open Finset

variable {k : ℕ}

/-- The edge of step `t` of the closed walk `w : Fin k → ℕ`: the unordered pair
`{w t, w (t + 1)}` (indices modulo `k`), written as the ordered pair
`(min (w t) (w (t + 1)), max (w t) (w (t + 1)))`. -/
def walkEdge (w : Fin k → ℕ) (t : Fin k) : ℕ × ℕ :=
  (min (w t) (w (finRotate k t)), max (w t) (w (finRotate k t)))

/-- The set `{walkEdge w t | t : Fin k}` of edges traversed by the closed walk `w`. -/
def walkEdges (w : Fin k → ℕ) : Finset (ℕ × ℕ) :=
  univ.image (walkEdge w)

/-- The multiplicity of the edge `p` in the closed walk `w`: the number of steps `t : Fin k`
with `walkEdge w t = p`. -/
def edgeMult (w : Fin k → ℕ) (p : ℕ × ℕ) : ℕ :=
  (univ.filter fun t => walkEdge w t = p).card

/-- The set `{w t | t : Fin k}` of vertices visited by the closed walk `w`. -/
def walkVertices (w : Fin k → ℕ) : Finset ℕ :=
  univ.image w

/-- **Normalized trace moment of an array.** For `X : ℕ → ℕ → Ω → ℝ`, `n k : ℕ` and `ω : Ω`,
`traceMoment X n k ω = (n (√n)^k)⁻¹ ∑_w ∏_{t : Fin k} X a_t b_t ω`, where `w` ranges over the maps
`Fin k → Fin n` and `(a_t, b_t) = walkEdge w t`. -/
noncomputable def traceMoment {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) * Real.sqrt n ^ k)⁻¹ *
    ∑ w : Fin k → Fin n, ∏ t, X (walkEdge (fun s => (w s : ℕ)) t).1
      (walkEdge (fun s => (w s : ℕ)) t).2 ω

/-- The edge of a step is written with its smaller end first. -/
theorem walkEdge_fst_le_snd (w : Fin k → ℕ) (t : Fin k) :
    (walkEdge w t).1 ≤ (walkEdge w t).2 :=
  min_le_max

end MathlibExt.Probability.WignerSemicircle
