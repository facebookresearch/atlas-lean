/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Cauchy sequences under norm domination

If two seminorms `N` and `P` on a vector space satisfy `N v ≤ c P v` for a constant `c > 0`, a
sequence that is Cauchy for `P` is Cauchy for `N`: the `P`-tolerance `ε / c` gives the
`N`-tolerance `ε`. Norms are the main case.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, Lemma 0.24.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cauchy sequences under norm domination.** Let `N` and `P` be seminorms, for instance norms,
on a vector space `X` over a normed field, and suppose `N v ≤ c * P v` for all `v` with a
constant `c > 0`. If a sequence `u` is Cauchy for `P`, that is, for every `ε > 0` there is `n₀`
with `P (u m - u n) < ε` for all `m, n ≥ n₀`, then it is Cauchy for `N` in the same sense.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, Lemma 0.24. -/
public theorem cauchy_of_seminorm_le_const_mul {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (N P : Seminorm 𝕜 X) {c : ℝ} (hc : 0 < c) (hNP : ∀ v, N v ≤ c * P v)
    (u : ℕ → X) (hu : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, P (u m - u n) < ε) :
    ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, N (u m - u n) < ε := by
  intro ε hε
  obtain ⟨n₀, h⟩ := hu (ε / c) (div_pos hε hc)
  refine ⟨n₀, fun m hm n hn => ?_⟩
  calc N (u m - u n) ≤ c * P (u m - u n) := hNP _
    _ < c * (ε / c) := mul_lt_mul_of_pos_left (h m hm n hn) hc
    _ = ε := by field_simp

end

end MetaMathlibExt
