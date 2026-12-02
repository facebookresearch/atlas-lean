/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfinitaryHalesJewett
public import MathlibExt.Combinatorics.InfinitaryHalesJewettCentral

/-!
# Infinitary Hales–Jewett theorems for variable words

Statements quoted in Aninda Chakraborty and Sayan Goswami, *An Analogue to the Infinitary
Hales–Jewett Theorem*, INTEGERS 24 (2024), Article A74. A variable word over an alphabet `A` is
a list over `Option A` in which the variable `none` occurs; `w(a)` replaces every occurrence of
the variable by the letter `a`. Theorem 1.1 (Hales–Jewett) and Theorem 1.7 (`n`-variable words)
are Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension` and
`Combinatorics.Subspace.exists_mono_in_high_dimension`.

Section 3 of the paper fixes an increasing sequence of finite alphabets `A_0 ⊆ A_1 ⊆ ⋯` with
union `A`. Its statements are rendered with `A : ℕ → Finset α`, `Monotone A`, and the covering
hypothesis `∀ x, ∃ i, x ∈ A i`, so that the ambient type `α` is the alphabet `A` itself and the
semigroup `S_0` of nonempty words over `A` under concatenation is `FreeSemigroup α`. An
`n`-variable word (an element of `S_n`) is an element `w` of `FreeSemigroup (α ⊕ Fin n)` in which
every variable `Sum.inr i` occurs, and `w(a⃗)` is `FreeSemigroup.map (Sum.elim id a⃗) w`. Words
are indexed from `0` rather than `1`; since the alphabets increase, a sequence indexed from `1`
with `w_i` evaluated over `A_i` shifts to one indexed from `0` with `w_i` evaluated over `A_i`
(and conversely), so the shift does not change the statements. Products `x₀ x₁ ⋯ x_l` in a
semigroup are written as left folds `List.foldl (· * ·) x₀ [x₁, …, x_l]`. The largeness
notions (piecewise syndetic sets, `J`-sets, central sets, `C`-sets) are the reusable
definitions of `MathlibExt.Combinatorics.SemigroupLargeness`.

Theorem 1.2 (Furstenberg and Katznelson, and independently Carlson) and Theorem 1.8
(Karagiannis) are proved as `infinitary_halesJewett` and
`infinitary_halesJewett_increasing_alphabets` in
`MathlibExt.Combinatorics.InfinitaryHalesJewettCentral`, which this module imports.
-/
