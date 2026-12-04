/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tensor embedding distance preserves the substitution rate

For a finite alphabet `Σ` and a fixed subsequence length `t ≥ 1`, the _tensor embedding_ of a
sequence `a ∈ Σⁿ` is the vector `T_a ∈ ℤ_{≥0}^{Σᵗ}` whose entry at `s = s₁⋯s_t` counts the index
tuples `1 ≤ i₁ < ⋯ < i_t ≤ n` with `a_{i₁}⋯a_{i_t} = s`, i.e. the number of occurrences of `s` as a
(gapped) subsequence of `a` (equations (1)-(2)). The normalized tensor embedding distance is
`d_te(a, b) = C(n, 2t-1)⁻¹ ‖T_a - T_b‖₂²`.

Lemma 1 (linear preservation of the mutation rate): let `a` be uniform on `Σⁿ` and, for
`r ∈ [0, 1]`, let `b` be obtained from `a` by independently replacing each `aᵢ`, with probability
`r`, by a character drawn uniformly from `Σ ∖ {aᵢ}` (substitutions only). Then, for fixed `t` and
`n → ∞`, `E[d_te(a, b)] = (1 + o(1)) · 2^{2t-1} · |Σ|^{-t+1} · r`: the expected embedding distance
is linear in the per-site substitution rate, with a constant independent of the sequences.

The substitution model draws from `Σ ∖ {aᵢ}`, which requires `|Σ| ≥ 2` (the source works over DNA);
the Lean statement records this implied hypothesis explicitly. `|Σ|^{-t+1}` is stated as
`1 / |Σ|^(t-1)`.

Sources: A. Joudaki, A. Meterez, H. Mustafa, R. Groot Koerkamp, A. Kahles and G. Rätsch,
"Aligning distant sequences to graphs using long seed sketches", Genome Research 33(7):1208-1217
(2023), Equations (1)-(2) and Lemma 1, doi:10.1101/gr.277659.123.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

open Filter Asymptotics

namespace WantedExt.Biology.ComputationalBiology.TensorEmbeddingDistanceWanted

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **tensor embedding count** `T_a(s)`: the number of strictly increasing index maps
`e : Fin t → Fin n` with `a (e j) = s j` for all `j`, i.e. the number of occurrences of `s` as a
(gapped) subsequence of `a` (equations (1)-(2)). -/
def tensorEmbedding {n t : ℕ} (a : Fin n → α) (s : Fin t → α) : ℕ :=
  (Finset.univ.filter (fun e : Fin t → Fin n => StrictMono e ∧ ∀ j, a (e j) = s j)).card

/-- The **normalized tensor embedding distance**
`d_te(a, b) = C(n, 2t-1)⁻¹ ∑_s (T_a(s) - T_b(s))²`. -/
noncomputable def tensorDist {n : ℕ} (t : ℕ) (a b : Fin n → α) : ℝ :=
  (∑ s : Fin t → α, ((tensorEmbedding a s : ℝ) - (tensorEmbedding b s : ℝ)) ^ 2) /
    (Nat.choose n (2 * t - 1) : ℝ)

/-- The **substitution kernel**: with probability `1 - r` the letter is kept, and with probability
`r` it is replaced by a uniformly drawn letter of `Σ ∖ {x}`. -/
noncomputable def substKernel (r : ℝ) (x y : α) : ℝ :=
  if y = x then 1 - r else r / ((Fintype.card α : ℝ) - 1)

/-- The **expected normalized tensor embedding distance** for uniform `a ∈ Σⁿ` and `b` obtained
from `a` by independent substitutions with per-site rate `r`: the joint law weights each pair
`(a, b)` by `|Σ|⁻ⁿ ∏ᵢ K(aᵢ, bᵢ)`. -/
noncomputable def expectedTensorDist (n t : ℕ) (r : ℝ) : ℝ :=
  ∑ a : Fin n → α, ∑ b : Fin n → α,
    ((∏ i, substKernel r (a i) (b i)) / (Fintype.card α : ℝ) ^ n) * tensorDist t a b

/-- **Tensor embedding distance preserves the substitution rate** (Lemma 1): for a finite alphabet
with `|Σ| ≥ 2` (so the substitution model is defined), a fixed subsequence length `t ≥ 1` and a
per-site substitution rate `r ∈ [0, 1]`, the expected normalized tensor embedding distance satisfies
`E[d_te] = (1 + o(1)) · 2^{2t-1} · |Σ|^{-t+1} · r` as `n → ∞`, i.e. it is linear in `r` with a
constant independent of the sequences. `|Σ|^{-t+1}` is written `1 / |Σ|^(t-1)`.

Source: Joudaki et al. (2023), Lemma 1. -/
public theorem_wanted tensor_embedding_preserves_substitution_rate
    (t : ℕ) (ht : 1 ≤ t) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hα : 2 ≤ Fintype.card α) :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      ∀ᶠ n in atTop, expectedTensorDist (α := α) n t r =
        (1 + o n) * ((2 : ℝ) ^ (2 * t - 1) / (Fintype.card α : ℝ) ^ (t - 1) * r)

end WantedExt.Biology.ComputationalBiology.TensorEmbeddingDistanceWanted
