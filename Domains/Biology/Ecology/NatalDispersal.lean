/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source–sink dichotomy in natal dispersal models

Cantrell, Cosner, Lou and Schreiber model a population on finitely many patches `ι` whose
individuals disperse only right after birth (natal dispersal). With `u_i` the density, or the
fraction of occupied sites, in patch `i`, adults in patch `j` produce offspring at the per-capita
rate `f_j(u_j)`, a fraction `d_ij` of these offspring settles in patch `i`, a fraction `s_i(u_i)`
of the settlers survives, and adults in patch `i` die at the per-capita rate `m_i(u_i)`:

  `Δu_i = s_i(u_i) ∑_j d_ij f_j(u_j) u_j - m_i(u_i) u_i`,

where `Δu_i = du_i/dt` in continuous time and `Δu_i = u_i(t + 1) - u_i(t)` in discrete time. The
right-hand side is `field d s f m u`, so in both times `u` is an equilibrium exactly when
`field d s f m u = 0`. The patch fitness is `g_i(x) = s_i(x) f_i(x) / m_i(x)`
(`patchFitness s f m i x`), which the source reads as the lifetime number of surviving offspring
of an individual that stays in patch `i` at the fixed density `x`.

At an equilibrium `u` with `u_i > 0`, `s_i(u_i) > 0` and `m_i(u_i) > 0` in every patch, divide
the equation of patch `i` by `s_i(u_i)` and sum over `i`. If every column of `d` sums to `1` (in
the source's reading, no individuals are lost while dispersing), then

  `∑_i (m_i(u_i) u_i / s_i(u_i)) (g_i(u_i) - 1) = ∑_i f_i(u_i) u_i - ∑_i ∑_j d_ij f_j(u_j) u_j = 0`.

The weights `m_i(u_i) u_i / s_i(u_i)` are positive, so the numbers `g_i(u_i) - 1` are all zero
(in the source's reading, every individual exactly replaces itself: an ideal free distribution)
or take both signs (a source–sink structure). If `g_i(u_i) = 1` in every patch, then
`s_i(u_i) f_i(u_i) = m_i(u_i) ≠ 0`, so the equation of patch `i` reads
`s_i(u_i) (∑_j d_ij f_j(u_j) u_j - f_i(u_i) u_i) = 0` with `s_i(u_i) ≠ 0`, and `u` is an
equilibrium exactly when `∑_j d_ij f_j(u_j) u_j = f_i(u_i) u_i` for every `i`: every patch receives
as many offspring as it produces.

## Main definitions

* `field d s f m u`: the vector with entries `s_i(u_i) ∑_j d_ij f_j(u_j) u_j - m_i(u_i) u_i`,
  for a real matrix `d`, real functions `s`, `f`, `m` and a real vector `u`.
* `patchFitness s f m i x`: `s_i(x) f_i(x) / m_i(x)`, with division by `0` read as `0`.

## Main results

* `source_sink_dichotomy`, for a real matrix `d` and real functions `s`, `f`, `m`:
  1. if `∑_i d_ij = 1` for every `j`, then at every `u` with `field d s f m u = 0` and with
     `u_i > 0`, `s_i(u_i) ≥ 0` and `m_i(u_i) > 0` for every `i`, either `g_i(u_i) = 1` for
     every `i`, or `g_i(u_i) < 1 < g_j(u_j)` for some `i` and `j`;
  2. at every `u` with `g_i(u_i) = 1` for every `i`, `field d s f m u = 0` if and only if
     `∑_j d_ij f_j(u_j) u_j = f_i(u_i) u_i` for every `i`.

## Implementation notes

The source assumes (A1)–(A4): `d` is nonnegative, column stochastic, and irreducible in continuous
time or primitive in discrete time; `f_i` and `s_i` are continuous, positive and non-increasing,
and `m_i` is continuous, positive and non-decreasing; `u_i f_i(u_i)` is strictly increasing (with
a stronger condition in discrete time); and `g_i` is strictly decreasing, with `g_i < 1` at high
density. Item 1 uses only the column sums of `d`, `u_i > 0`, `m_i(u_i) > 0` and `s_i(u_i) ≥ 0`;
at an equilibrium the last two and `u_i > 0` give `s_i(u_i) > 0`. Item 2 uses only
`g_i(u_i) = 1`, and not the source's assumption that every patch is a source (`g_i(0) > 1`),
under which the source defines the carrying capacity of patch `i` as the unique `x > 0` with
`g_i(x) = 1`. The source proves item 1 with a spectral-radius inequality (its Lemma 2.3) and the
sum above; the sum alone suffices. The functions are defined on all of `ℝ`, which covers both
state spaces of the source, `[0, ∞)` for densities and `[0, 1]` for occupancy frequencies. The
Mouquet–Loreau metapopulation model is the case `s_i(x) = 1 - x`, `f_i(x) = b_i`, `m_i(x) = m_i`,
with `g_i(x) = b_i (1 - x) / m_i`; its right-hand side is the network Levins field
`MathlibExt.Biology.Ecology.LevinsNetwork.field` with colonization matrix `d * diagonal b` and
extinction rates `m_i` (see the tests for both).

## References

* R. S. Cantrell, C. Cosner, Y. Lou and S. J. Schreiber, *Evolution of natal dispersal in
  spatially heterogenous environments*, arXiv:1608.08314v2 (2016): Section 2 (the model (2.1),
  assumptions (A1)–(A4), the patch fitness (2.2), the Mouquet–Loreau model in Section 2.1.1,
  Theorem 1) and Section 3.1 (Lemma 3.1). The arXiv record gives the journal reference
  Math. Biosci. 283 (2017), 136–144.
-/

@[expose] public section

namespace Domains.Biology.Ecology.NatalDispersal

open Finset

variable {ι : Type*}

/-- **Natal dispersal model: patch fitness.** For real functions `s f m : ι → ℝ → ℝ`, a patch
`i : ι` and a real `x`, `patchFitness s f m i x = s i x * f i x / m i x`, with division by `0`
read as `0`, so that the value is `0` when `m i x = 0`.

The source's version: Cantrell, Cosner, Lou and Schreiber define `g_i` on their state space `S`
(`[0, ∞)` for densities, `[0, 1]` for occupancy frequencies), for continuous, positive `s_i`,
`f_i` and `m_i`, with `s_i` and `f_i` non-increasing and `m_i` non-decreasing (their (A2)).

Source: Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1, equation (2.2). -/
noncomputable def patchFitness (s f m : ι → ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  s i x * f i x / m i x

variable [Fintype ι]

/-- **Natal dispersal model: right-hand side.** For a finite set of patches `ι`, a real matrix
`d : Matrix ι ι ℝ`, real functions `s f m : ι → ℝ → ℝ` and a real vector `u : ι → ℝ`,
`field d s f m u : ι → ℝ` is the vector with entries
`field d s f m u i = s i (u i) * ∑ j, d i j * f j (u j) * u j - m i (u i) * u i`.

The source's version: Cantrell, Cosner, Lou and Schreiber write this right-hand side for `n`
patches and `u ∈ S^n`, with `S = [0, ∞)` (densities) or `S = [0, 1]` (occupancy frequencies),
under their assumptions (A1)–(A4), among them that `d` is nonnegative and column stochastic and
that `s_i`, `f_i` and `m_i` are continuous and positive on `S`.

Source: Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1, the right-hand side
of equation (2.1). -/
def field (d : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i => s i (u i) * ∑ j, d i j * f j (u j) * u j - m i (u i) * u i

/-- **Natal dispersal: equilibrium fitness dichotomy and ideal free equilibrium criterion.**
Let `ι` be a finite set of patches, `d : Matrix ι ι ℝ` a real matrix and `s f m : ι → ℝ → ℝ` real
functions, and write `g i x = patchFitness s f m i x = s i x * f i x / m i x`.

1. Suppose that `∑ i, d i j = 1` for every `j`: every column of `d` sums to `1`, as Mathlib's
   `Matrix.sum_col_of_mem_colStochastic` gives for every `d ∈ Matrix.colStochastic ℝ ι`. Let
   `u : ι → ℝ` satisfy `field d s f m u = 0` and, for every `i`, `0 < u i`, `0 ≤ s i (u i)` and
   `0 < m i (u i)`. Then either `g i (u i) = 1` for every `i`, or there are `i` and `j` with
   `g i (u i) < 1` and `1 < g j (u j)`.
2. Let `u : ι → ℝ` satisfy `g i (u i) = 1` for every `i`. Then `field d s f m u = 0` if and only
   if `∑ j, d i j * f j (u j) * u j = f i (u i) * u i` for every `i`.

Here `field d s f m u = 0` says that `u` is an equilibrium of
`Δu_i = s_i(u_i) ∑_j d_ij f_j(u_j) u_j - m_i(u_i) u_i`, both in continuous time
(`Δu_i = du_i/dt`) and in discrete time (`Δu_i = u_i(t + 1) - u_i(t)`). In item 2,
`g i (u i) = 1` forces `m i (u i) ≠ 0`, since `g i (u i)` is `0` when `m i (u i) = 0`, with
division by `0` read as `0`.

The source's version: Cantrell, Cosner, Lou and Schreiber prove item 1 (their Theorem 1) at
positive equilibria `u* ∈ S^n`, with `S = [0, ∞)` or `S = [0, 1]`, under their assumptions
(A1)–(A4): `d` is nonnegative, column stochastic, and irreducible in continuous time or primitive
in discrete time; `f_i` and `s_i` are continuous, positive and non-increasing and `m_i` is
continuous, positive and non-decreasing on `S`; `u_i f_i(u_i)` is strictly increasing, with a
stronger condition in discrete time; and `g_i` is strictly decreasing on `S`, with
`lim_{x → ∞} g_i(x) < 1` for densities and `g_i(1) < 1` for frequencies. They prove item 2 (their
Lemma 3.1) when moreover `g_i(0) > 1` for every `i`. Of these assumptions, item 1 above keeps only
the column sums of `d` and signs of `s` and `m` at `u`; item 2 keeps none of them, nor
`g_i(0) > 1`.

Source: Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Theorem 1 (item 1) and Lemma 3.1
(item 2). -/
theorem source_sink_dichotomy (d : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) :
    ((∀ j, ∑ i, d i j = 1) → ∀ u : ι → ℝ, field d s f m u = 0 → (∀ i, 0 < u i) →
        (∀ i, 0 ≤ s i (u i)) → (∀ i, 0 < m i (u i)) →
        (∀ i, patchFitness s f m i (u i) = 1) ∨
          ∃ i j, patchFitness s f m i (u i) < 1 ∧ 1 < patchFitness s f m j (u j)) ∧
      ∀ u : ι → ℝ, (∀ i, patchFitness s f m i (u i) = 1) →
        (field d s f m u = 0 ↔ ∀ i, ∑ j, d i j * f j (u j) * u j = f i (u i) * u i) := by
  refine ⟨fun hd u he hu hs hm => ?_, fun u hg => ?_⟩
  · -- The equilibrium equation of patch `i`, `s_i ∑_j d_ij f_j u_j = m_i u_i`.
    have heq : ∀ i, s i (u i) * ∑ j, d i j * f j (u j) * u j = m i (u i) * u i := fun i => by
      have := congrFun he i
      simp only [field, Pi.zero_apply] at this
      linarith
    -- For `u_i > 0`, `m_i(u_i) > 0` and `s_i(u_i) ≥ 0`, the equation forces `s_i(u_i) > 0`.
    have hs' : ∀ i, 0 < s i (u i) := fun i => by
      refine (hs i).lt_of_ne fun h => ?_
      have h0 := heq i
      rw [← h, zero_mul] at h0
      exact (mul_pos (hm i) (hu i)).ne h0
    -- The weight `w_i = m_i(u_i) u_i / s_i(u_i)` is positive, as `m_i(u_i)`, `u_i` and `s_i(u_i)`
    -- are.
    have hw : ∀ i, 0 < m i (u i) * u i / s i (u i) := fun i =>
      div_pos (mul_pos (hm i) (hu i)) (hs' i)
    -- As `s_i(u_i) ≠ 0` and `m_i(u_i) ≠ 0`, the equation of patch `i` gives
    -- `w_i (g_i(u_i) - 1) = f_i(u_i) u_i - ∑_j d_ij f_j(u_j) u_j`.
    have hterm : ∀ i, m i (u i) * u i / s i (u i) * (patchFitness s f m i (u i) - 1) =
        f i (u i) * u i - ∑ j, d i j * f j (u j) * u j := fun i => by
      have hsi := (hs' i).ne'
      have hmi := (hm i).ne'
      rw [patchFitness]
      field_simp
      linear_combination heq i
    -- As every column of `d` sums to `1`, the weighted sum of the `g_i(u_i) - 1` vanishes.
    have hsum : ∑ i, m i (u i) * u i / s i (u i) * (patchFitness s f m i (u i) - 1) = 0 := by
      have hswap : ∑ i, ∑ j, d i j * f j (u j) * u j = ∑ j, f j (u j) * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, hd j, one_mul]
      simp only [hterm, Finset.sum_sub_distrib, hswap, sub_self]
    by_cases hall : ∀ i, patchFitness s f m i (u i) = 1
    · exact Or.inl hall
    · obtain ⟨k, hk⟩ := not_forall.1 hall
      have hne : ∃ i ∈ (univ : Finset ι),
          m i (u i) * u i / s i (u i) * (patchFitness s f m i (u i) - 1) ≠ 0 :=
        ⟨k, mem_univ k, mul_ne_zero (hw k).ne' (sub_ne_zero.2 hk)⟩
      obtain ⟨i, -, hi⟩ := exists_neg_of_sum_zero_of_exists_nonzero _ hsum hne
      obtain ⟨j, -, hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hsum hne
      exact Or.inr ⟨i, j, sub_neg.1 (neg_of_mul_neg_right hi (hw i).le),
        sub_pos.1 (pos_of_mul_pos_right hj (hw j).le)⟩
  · -- For `g_i(u_i) = 1`, `m_i(u_i) ≠ 0` (else `g_i(u_i) = 0`), so `s_i f_i = m_i` at `u_i`.
    have hm0 : ∀ i, m i (u i) ≠ 0 := fun i h0 => by
      have := hg i
      simp [patchFitness, h0] at this
    have hsf : ∀ i, s i (u i) * f i (u i) = m i (u i) := fun i =>
      (div_eq_one_iff_eq (hm0 i)).1 (hg i)
    have hs0 : ∀ i, s i (u i) ≠ 0 := fun i h0 => hm0 i (by rw [← hsf i, h0, zero_mul])
    -- As `s_i f_i = m_i` at `u_i`, entry `i` of the field is
    -- `s_i(u_i) (∑_j d_ij f_j(u_j) u_j - f_i(u_i) u_i)`.
    have hfield : ∀ i, field d s f m u i =
        s i (u i) * (∑ j, d i j * f j (u j) * u j - f i (u i) * u i) := fun i => by
      simp only [field, ← hsf i]
      ring
    constructor
    · intro he i
      have h0 := congrFun he i
      rw [hfield, Pi.zero_apply, mul_eq_zero] at h0
      exact sub_eq_zero.1 (h0.resolve_left (hs0 i))
    · intro hb
      funext i
      rw [hfield, hb i, sub_self, mul_zero, Pi.zero_apply]

end Domains.Biology.Ecology.NatalDispersal
