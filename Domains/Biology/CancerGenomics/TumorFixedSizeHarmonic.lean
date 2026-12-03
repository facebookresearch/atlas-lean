/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The fixed-size site frequency spectrum of a birth–death tumour: the harmonic system

Stop a birth–death tumour (division rate `r₀`, death rate `d₀`, `p₀ = d₀ / r₀ ∈ [0, 1)`) when it
first has `N ≥ 2` cells. Follow one mutation through the jump chain of the population: the state
`(ℓ, m)` counts the cells that carry it (`ℓ`) and those that do not (`m`). From `(ℓ, m)` with
`0 < ℓ + m < N` the chain moves to `(ℓ + 1, m)`, `(ℓ - 1, m)`, `(ℓ, m + 1)`, `(ℓ, m - 1)` with
probabilities `ℓ / ((ℓ+m)(1+p₀))`, `ℓ p₀ / ((ℓ+m)(1+p₀))`, `m / ((ℓ+m)(1+p₀))`,
`m p₀ / ((ℓ+m)(1+p₀))`, and it is absorbed at `(0, 0)` and on the line `ℓ + m = N`. On
`S_N = {(ℓ, m) | ℓ + m ≤ N}`, the probability `h^{(r,s)}_{(ℓ,m)}` of absorption at `(r, s)` in
`A = {(0, 0)} ∪ {(r, s) | r + s = N}` solves the harmonic system (23) at the states with
`ℓ, m ≥ 1` and `ℓ + m < N`, with the boundary conditions (52) given by the gambler's-ruin
probability `(1 - p₀^ℓ) / (1 - p₀^N)` on the axes and by `δ_{r,ℓ}` on the line `ℓ + m = N`.

This file defines the system (`IsFixedSizeHarmonic`), proves its maximum principle, and shows that
for `p ≥ 0` it has exactly one solution on `S_N` (`absorptionProb`), with values in `[0, 1]` for
`p < 1` and summing to `1` over the targets of `A`. The expected fixed-size spectrum of
Proposition 2(2) is `(w / q₀) · fixedSizeSpectrum N p₀ j`; the stochastic statement is in
`WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted`. Without cell death (`p = 0`)
the solution is the Pólya urn's, and `fixedSizeSpectrum_zero` shows
`fixedSizeSpectrum N 0 j = N / (j (j+1))` for `1 ≤ j ≤ N - 1`: the exact `1/j²` law.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Proposition 2(2), eqs. (22)–(23), and
Appendix B, eqs. (49)–(52). <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open Finset

namespace Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-- The state space `S_N = {(ℓ, m) | ℓ, m ≥ 0, ℓ + m ≤ N}` of the pair (cells carrying a given
mutation, cells without it), as a finite set.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2). -/
def fixedSizeStates (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N + 1) ×ˢ range (N + 1)).filter fun x ↦ x.1 + x.2 ≤ N

/-- The absorbing targets `A = {(0, 0)} ∪ {(r, s) | r, s ≥ 0, r + s = N}`, as a finite set.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2). -/
def absorbingTargets (N : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) ((range (N + 1)).image fun r ↦ (r, N - r))

/-- The gambler's-ruin probability `(1 - p^ℓ) / (1 - p^N)` that the population random walk, which
steps up with probability `1 / (1 + p)` and down with probability `p / (1 + p)`, reaches `N` before
`0` from `ℓ` (eq. (50)); Lean's `x / 0 = 0` applies when `p^N = 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix B, eq. (50). -/
noncomputable def reachProb (N : ℕ) (p : ℝ) (ℓ : ℕ) : ℝ := (1 - p ^ ℓ) / (1 - p ^ N)

/-- **The harmonic system (23) with the boundary conditions (52).** For `N`, `p` and a target
`(r, s)`, the function `h : ℕ → ℕ → ℝ` (with `h ℓ m` for `h^{(r,s)}_{(ℓ,m)}`) satisfies, on
`S_N = {(ℓ, m) | ℓ + m ≤ N}`:

* (23) `(ℓ + m)(1 + p) h_{(ℓ,m)}
  = ℓ h_{(ℓ+1,m)} + ℓ p h_{(ℓ-1,m)} + m h_{(ℓ,m+1)} + m p h_{(ℓ,m-1)}`
  for `ℓ, m ≥ 1` and `ℓ + m < N`;
* (52) on the axis `m = 0`, for `0 ≤ ℓ ≤ N`:
  `h^{(N,0)}_{(ℓ,0)} = 1 - h^{(0,0)}_{(ℓ,0)} = (1 - p^ℓ) / (1 - p^N)`, and
  `h^{(r,s)}_{(ℓ,0)} = 0` for `(r, s) ∉ {(0, 0), (N, 0)}`;
* (52) on the axis `ℓ = 0`, for `0 ≤ m ≤ N`:
  `h^{(0,N)}_{(0,m)} = 1 - h^{(0,0)}_{(0,m)} = (1 - p^m) / (1 - p^N)`, and
  `h^{(r,s)}_{(0,m)} = 0` for `(r, s) ∉ {(0, 0), (0, N)}`;
* (52) on the line `ℓ + m = N`, for `1 ≤ ℓ ≤ N - 1`: `h^{(r,s)}_{(ℓ,N-ℓ)} = 1` if
  `(r, s) = (ℓ, N - ℓ)` and `0` otherwise (`δ_{r,ℓ}` for the targets with `r + s = N`, and `0` for
  `(0, 0)`).

Values of `h` off `S_N` are not constrained. The source takes `N ≥ 2`, `p = p₀ ∈ [0, 1)` and
`(r, s) ∈ A`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eq. (23), and
Appendix B, eq. (52). -/
structure IsFixedSizeHarmonic (N : ℕ) (p : ℝ) (r s : ℕ) (h : ℕ → ℕ → ℝ) : Prop where
  interior : ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ℓ + m < N →
    ((ℓ : ℝ) + m) * (1 + p) * h ℓ m =
      ℓ * h (ℓ + 1) m + ℓ * p * h (ℓ - 1) m + m * h ℓ (m + 1) + m * p * h ℓ (m - 1)
  bottom : ∀ ℓ : ℕ, ℓ ≤ N → h ℓ 0 =
    if (r, s) = (N, 0) then reachProb N p ℓ
    else if (r, s) = (0, 0) then 1 - reachProb N p ℓ else 0
  left : ∀ m : ℕ, m ≤ N → h 0 m =
    if (r, s) = (0, N) then reachProb N p m
    else if (r, s) = (0, 0) then 1 - reachProb N p m else 0
  diagonal : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ N - 1 → h ℓ (N - ℓ) = if (r, s) = (ℓ, N - ℓ) then 1 else 0

/-- A pair `(ℓ, m)` lies in `S_N` exactly when `ℓ + m ≤ N`. -/
lemma mem_fixedSizeStates {N ℓ m : ℕ} : (ℓ, m) ∈ fixedSizeStates N ↔ ℓ + m ≤ N := by
  simp only [fixedSizeStates, mem_filter, mem_product, mem_range]
  omega

/-- **The maximum principle for the harmonic system.** Let `p ≥ 0` and let `d : ℕ → ℕ → ℝ` satisfy
the homogeneous equations (23) at every `(ℓ, m)` with `ℓ, m ≥ 1`, `ℓ + m < N`. If `d ≤ 0` at every
boundary state of `S_N` (`ℓ = 0`, `m = 0` or `ℓ + m = N`), then `d ≤ 0` on all of `S_N`. -/
theorem le_zero_of_harmonic {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {d : ℕ → ℕ → ℝ}
    (hint : ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ℓ + m < N →
      ((ℓ : ℝ) + m) * (1 + p) * d ℓ m =
        ℓ * d (ℓ + 1) m + ℓ * p * d (ℓ - 1) m + m * d ℓ (m + 1) + m * p * d ℓ (m - 1))
    (hbd : ∀ ℓ m : ℕ, ℓ + m ≤ N → (ℓ = 0 ∨ m = 0 ∨ ℓ + m = N) → d ℓ m ≤ 0) :
    ∀ ℓ m : ℕ, ℓ + m ≤ N → d ℓ m ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ℓ₁, m₁, h₁N, h₁pos⟩ := hcon
  obtain ⟨x, hxS, hxmax⟩ := (fixedSizeStates N).exists_max_image (fun x ↦ d x.1 x.2)
    ⟨(ℓ₁, m₁), mem_fixedSizeStates.2 h₁N⟩
  have hx : x.1 + x.2 ≤ N := mem_fixedSizeStates.1 hxS
  have hle : ∀ a b : ℕ, a + b ≤ N → d a b ≤ d x.1 x.2 := fun a b hab ↦
    hxmax (a, b) (mem_fixedSizeStates.2 hab)
  have hMpos : 0 < d x.1 x.2 := h₁pos.trans_le (hle ℓ₁ m₁ h₁N)
  have key : ∀ n : ℕ, x.1 + n + x.2 ≤ N → d (x.1 + n) x.2 = d x.1 x.2 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hl : 1 ≤ x.1 + n := by
        by_contra h0
        have := hbd (x.1 + n) x.2 (by omega) (Or.inl (by omega))
        linarith
      have hm : 1 ≤ x.2 := by
        by_contra h0
        have := hbd (x.1 + n) x.2 (by omega) (Or.inr (Or.inl (by omega)))
        linarith
      have heq := hint (x.1 + n) x.2 hl hm (by omega)
      have b1 := hle (x.1 + n + 1) x.2 (by omega)
      have b2 := hle (x.1 + n - 1) x.2 (by omega)
      have b3 := hle (x.1 + n) (x.2 + 1) (by omega)
      have b4 := hle (x.1 + n) (x.2 - 1) (by omega)
      rw [hprev] at heq
      have hL : (1 : ℝ) ≤ ((x.1 + n : ℕ) : ℝ) := by exact_mod_cast hl
      have hM : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hm
      have t2 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ((x.1 + n : ℕ) : ℝ)) hp)
        (sub_nonneg.2 b2)
      have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ (x.2 : ℝ)) (sub_nonneg.2 b3)
      have t4 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (x.2 : ℝ)) hp)
        (sub_nonneg.2 b4)
      have hmul : ((x.1 + n : ℕ) : ℝ) * d x.1 x.2 ≤ ((x.1 + n : ℕ) : ℝ) * d (x.1 + n + 1) x.2 := by
        linarith
      have := le_of_mul_le_mul_left hmul (by linarith)
      exact le_antisymm b1 this
  have hdiag := key (N - x.1 - x.2) (by omega)
  have hb := hbd (x.1 + (N - x.1 - x.2)) x.2 (by omega) (Or.inr (Or.inr (by omega)))
  linarith

/-- A solution of the homogeneous system (23) (`p ≥ 0`) that vanishes at every boundary state of
`S_N` vanishes on all of `S_N`. -/
theorem eq_zero_of_harmonic {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {d : ℕ → ℕ → ℝ}
    (hint : ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ℓ + m < N →
      ((ℓ : ℝ) + m) * (1 + p) * d ℓ m =
        ℓ * d (ℓ + 1) m + ℓ * p * d (ℓ - 1) m + m * d ℓ (m + 1) + m * p * d ℓ (m - 1))
    (hbd : ∀ ℓ m : ℕ, ℓ + m ≤ N → (ℓ = 0 ∨ m = 0 ∨ ℓ + m = N) → d ℓ m = 0) :
    ∀ ℓ m : ℕ, ℓ + m ≤ N → d ℓ m = 0 := by
  intro ℓ m hlm
  refine le_antisymm (le_zero_of_harmonic hp hint (fun a b hab hb ↦ (hbd a b hab hb).le) ℓ m hlm)
    ?_
  have := le_zero_of_harmonic (d := fun a b ↦ -d a b) hp (fun a b ha hb hab ↦ by
      have := hint a b ha hb hab
      linarith) (fun a b hab hb ↦ by simp [hbd a b hab hb]) ℓ m hlm
  linarith

/-- The boundary value of `h^{(r,s)}` at a boundary state `(ℓ, m)` of `S_N`, read off (52): the
axis `m = 0` first, then the axis `ℓ = 0`, then the line `ℓ + m = N`. -/
private noncomputable def boundaryValue (N : ℕ) (p : ℝ) (r s ℓ m : ℕ) : ℝ :=
  if m = 0 then
    (if (r, s) = (N, 0) then reachProb N p ℓ else if (r, s) = (0, 0) then 1 - reachProb N p ℓ
      else 0)
  else if ℓ = 0 then
    (if (r, s) = (0, N) then reachProb N p m else if (r, s) = (0, 0) then 1 - reachProb N p m
      else 0)
  else if (r, s) = (ℓ, m) then 1 else 0

private lemma reachProb_zero (N : ℕ) (p : ℝ) : reachProb N p 0 = 0 := by
  simp [reachProb]

/-- The boundary values are consistent at the corner `(0, 0)` shared by the two axes. -/
private lemma boundaryValue_left (N : ℕ) (p : ℝ) (r s m : ℕ) :
    boundaryValue N p r s 0 m =
      if (r, s) = (0, N) then reachProb N p m
      else if (r, s) = (0, 0) then 1 - reachProb N p m else 0 := by
  unfold boundaryValue
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [reachProb_zero, ↓reduceIte, sub_zero, Prod.mk.injEq]
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> by_cases hN : N = 0 <;> simp_all
  · simp [hm.ne']

private abbrev States (N : ℕ) := ↥(fixedSizeStates N)

/-- Extension by zero of a function on `S_N`. -/
private noncomputable def extend {N : ℕ} (v : States N → ℝ) (ℓ m : ℕ) : ℝ :=
  if h : (ℓ, m) ∈ fixedSizeStates N then v ⟨(ℓ, m), h⟩ else 0

private lemma extend_add {N : ℕ} (v w : States N → ℝ) (ℓ m : ℕ) :
    extend (v + w) ℓ m = extend v ℓ m + extend w ℓ m := by
  unfold extend
  split_ifs <;> simp

private lemma extend_smul {N : ℕ} (c : ℝ) (v : States N → ℝ) (ℓ m : ℕ) :
    extend (c • v) ℓ m = c * extend v ℓ m := by
  unfold extend
  split_ifs <;> simp

private lemma extend_of_mem {N : ℕ} (v : States N → ℝ) (x : States N) :
    extend v x.1.1 x.1.2 = v x := by
  simp [extend, x.2]

/-- The linear operator of the system: the residual of (23) at interior states, the value
elsewhere. -/
private noncomputable def residual (N : ℕ) (p : ℝ) (v : States N → ℝ) (x : States N) : ℝ :=
  if 1 ≤ x.1.1 ∧ 1 ≤ x.1.2 ∧ x.1.1 + x.1.2 < N then
    ((x.1.1 : ℝ) + x.1.2) * (1 + p) * extend v x.1.1 x.1.2 -
      (x.1.1 * extend v (x.1.1 + 1) x.1.2 + x.1.1 * p * extend v (x.1.1 - 1) x.1.2 +
        x.1.2 * extend v x.1.1 (x.1.2 + 1) + x.1.2 * p * extend v x.1.1 (x.1.2 - 1))
  else v x

private noncomputable def residualMap (N : ℕ) (p : ℝ) : (States N → ℝ) →ₗ[ℝ] (States N → ℝ) where
  toFun := residual N p
  map_add' v w := by
    funext x
    simp only [residual, Pi.add_apply, extend_add]
    split_ifs <;> ring
  map_smul' c v := by
    funext x
    simp only [residual, Pi.smul_apply, extend_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma residualMap_injective (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Function.Injective (residualMap N p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hres : ∀ x, residual N p v x = 0 := fun x ↦ congrFun hv x
  have hzero := eq_zero_of_harmonic (N := N) (d := extend v) hp
    (fun ℓ m hl hm hlm ↦ by
      have := hres ⟨(ℓ, m), mem_fixedSizeStates.2 hlm.le⟩
      simp only [residual, hl, hm, hlm, and_self, ↓reduceIte] at this
      linarith)
    (fun ℓ m hlm hb ↦ by
      have := hres ⟨(ℓ, m), mem_fixedSizeStates.2 hlm⟩
      have hni : ¬ (1 ≤ ℓ ∧ 1 ≤ m ∧ ℓ + m < N) := by omega
      simp only [residual, hni, ↓reduceIte] at this
      simpa [extend, mem_fixedSizeStates.2 hlm] using this)
  funext x
  have := hzero x.1.1 x.1.2 (mem_fixedSizeStates.1 x.2)
  rwa [extend_of_mem] at this

/-- **Existence of a solution.** For every `N`, every `p ≥ 0` and every target `(r, s)`, the
harmonic system (23) with the boundary conditions (52) has a solution.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix B, eqs. (23), (52). -/
theorem exists_isFixedSizeHarmonic (N : ℕ) {p : ℝ} (hp : 0 ≤ p) (r s : ℕ) :
    ∃ h : ℕ → ℕ → ℝ, IsFixedSizeHarmonic N p r s h := by
  have hsurj := LinearMap.injective_iff_surjective.1 (residualMap_injective N hp)
  obtain ⟨v, hv⟩ := hsurj fun x ↦
    if 1 ≤ x.1.1 ∧ 1 ≤ x.1.2 ∧ x.1.1 + x.1.2 < N then 0 else boundaryValue N p r s x.1.1 x.1.2
  have hres : ∀ x, residual N p v x = if 1 ≤ x.1.1 ∧ 1 ≤ x.1.2 ∧ x.1.1 + x.1.2 < N then 0
      else boundaryValue N p r s x.1.1 x.1.2 := fun x ↦ congrFun hv x
  have hbd : ∀ ℓ m : ℕ, ℓ + m ≤ N → (ℓ = 0 ∨ m = 0 ∨ ℓ + m = N) →
      extend v ℓ m = boundaryValue N p r s ℓ m := by
    intro ℓ m hlm hb
    have := hres ⟨(ℓ, m), mem_fixedSizeStates.2 hlm⟩
    have hni : ¬ (1 ≤ ℓ ∧ 1 ≤ m ∧ ℓ + m < N) := by omega
    simp only [residual, hni, ↓reduceIte] at this
    simpa [extend, mem_fixedSizeStates.2 hlm] using this
  refine ⟨extend v, ⟨fun ℓ m hl hm hlm ↦ ?_, fun ℓ hℓ ↦ ?_, fun m hm ↦ ?_, fun ℓ hl hlN ↦ ?_⟩⟩
  · have := hres ⟨(ℓ, m), mem_fixedSizeStates.2 hlm.le⟩
    simp only [residual, hl, hm, hlm, and_self, ↓reduceIte] at this
    linarith
  · rw [hbd ℓ 0 (by omega) (Or.inr (Or.inl rfl))]
    simp [boundaryValue]
  · rw [hbd 0 m (by omega) (Or.inl rfl), boundaryValue_left]
  · rw [hbd ℓ (N - ℓ) (by omega) (Or.inr (Or.inr (by omega)))]
    have h1 : N - ℓ ≠ 0 := by omega
    have h2 : ℓ ≠ 0 := by omega
    simp [boundaryValue, h1, h2]

/-- **The absorption probabilities `h^{(r,s)}_{(ℓ,m)}`**: for `p ≥ 0`, the solution on `S_N` of
the harmonic system (23) with the boundary conditions (52) (`absorptionProb_spec`), unique there
(`eq_absorptionProb`), extended by `0` off `S_N`; for `p < 0` it is `0`. For `p = p₀ ∈ [0, 1)` it
is the probability that the chain (cells carrying a given mutation, cells without it), started at
`(ℓ, m)`, is absorbed at `(r, s)`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), and Appendix
B. -/
noncomputable def absorptionProb (N : ℕ) (p : ℝ) (r s : ℕ) (ℓ m : ℕ) : ℝ :=
  if hp : 0 ≤ p then
    (if ℓ + m ≤ N then Classical.choose (exists_isFixedSizeHarmonic N hp r s) ℓ m else 0)
  else 0

/-- For `p ≥ 0`, `absorptionProb N p r s` solves the system (23) with the boundary conditions
(52). -/
theorem absorptionProb_spec (N : ℕ) {p : ℝ} (hp : 0 ≤ p) (r s : ℕ) :
    IsFixedSizeHarmonic N p r s (absorptionProb N p r s) := by
  have hc := Classical.choose_spec (exists_isFixedSizeHarmonic N hp r s)
  have hval : ∀ ℓ m, ℓ + m ≤ N → absorptionProb N p r s ℓ m =
      Classical.choose (exists_isFixedSizeHarmonic N hp r s) ℓ m := by
    intro ℓ m hlm
    simp [absorptionProb, hp, hlm]
  refine ⟨fun ℓ m hl hm hlm ↦ ?_, fun ℓ hℓ ↦ ?_, fun m hm ↦ ?_, fun ℓ hl hlN ↦ ?_⟩
  · rw [hval ℓ m (by omega), hval (ℓ + 1) m (by omega), hval (ℓ - 1) m (by omega),
      hval ℓ (m + 1) (by omega), hval ℓ (m - 1) (by omega)]
    exact hc.interior ℓ m hl hm hlm
  · rw [hval ℓ 0 (by omega)]
    exact hc.bottom ℓ hℓ
  · rw [hval 0 m (by omega)]
    exact hc.left m hm
  · rw [hval ℓ (N - ℓ) (by omega)]
    exact hc.diagonal ℓ hl hlN

/-- **Uniqueness.** For `p ≥ 0`, every solution of the system (23) with the boundary conditions
(52) agrees with `absorptionProb N p r s` on `S_N = {(ℓ, m) | ℓ + m ≤ N}`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), and Appendix
B. -/
theorem eq_absorptionProb {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {r s : ℕ} {h : ℕ → ℕ → ℝ}
    (hh : IsFixedSizeHarmonic N p r s h) {ℓ m : ℕ} (hlm : ℓ + m ≤ N) :
    h ℓ m = absorptionProb N p r s ℓ m := by
  have ha := absorptionProb_spec N hp r s
  have := eq_zero_of_harmonic (N := N) (d := fun a b ↦ h a b - absorptionProb N p r s a b) hp
    (fun a b ha' hb hab ↦ by
      have e1 := hh.interior a b ha' hb hab
      have e2 := ha.interior a b ha' hb hab
      linear_combination e1 - e2)
    (fun a b hab hb ↦ by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simp [hh.left b (by omega), ha.left b (by omega)]
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp [hh.bottom a (by omega), ha.bottom a (by omega)]
      obtain rfl : b = N - a := by omega
      simp [hh.diagonal a ha0 (by omega), ha.diagonal a ha0 (by omega)]) ℓ m hlm
  linarith

/-- For `0 ≤ p < 1` and `ℓ ≤ N`, the gambler's-ruin probability `(1 - p^ℓ) / (1 - p^N)` lies in
`[0, 1]`. -/
theorem reachProb_mem_Icc {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {ℓ : ℕ} (hℓ : ℓ ≤ N) :
    reachProb N p ℓ ∈ Set.Icc 0 1 := by
  unfold reachProb
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : ℓ = 0 := by omega
    simp
  have hpN : p ^ N < 1 := pow_lt_one₀ hp0 hp1 hN.ne'
  have hle : p ^ N ≤ p ^ ℓ := pow_le_pow_of_le_one hp0 hp1.le hℓ
  have hpl : p ^ ℓ ≤ 1 := pow_le_one₀ hp0 hp1.le
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- **The absorption probabilities are probabilities.** For `0 ≤ p < 1`, every `N`, every target
`(r, s)` and every `(ℓ, m) ∈ S_N`, `0 ≤ h^{(r,s)}_{(ℓ,m)} ≤ 1`. -/
theorem absorptionProb_mem_Icc (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (r s : ℕ) {ℓ m : ℕ}
    (hlm : ℓ + m ≤ N) : absorptionProb N p r s ℓ m ∈ Set.Icc 0 1 := by
  have ha := absorptionProb_spec N hp0 r s
  have hbd : ∀ a b : ℕ, a + b ≤ N → (a = 0 ∨ b = 0 ∨ a + b = N) →
      absorptionProb N p r s a b ∈ Set.Icc 0 1 := by
    intro a b hab hb
    have hr := fun k (hk : k ≤ N) ↦ reachProb_mem_Icc hp0 hp1 hk
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [ha.left b (by omega)]
      have := hr b (by omega)
      split_ifs
      · exact this
      · exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [ha.bottom a (by omega)]
      have := hr a (by omega)
      split_ifs
      · exact this
      · exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · simp
    obtain rfl : b = N - a := by omega
    rw [ha.diagonal a ha0 (by omega)]
    split_ifs <;> simp
  constructor
  · have := le_zero_of_harmonic (N := N) (d := fun a b ↦ -absorptionProb N p r s a b) hp0
      (fun a b ha' hb hab ↦ by
        have := ha.interior a b ha' hb hab
        linarith)
      (fun a b hab hb ↦ by simpa using (hbd a b hab hb).1) ℓ m hlm
    linarith
  · have := le_zero_of_harmonic (N := N) (d := fun a b ↦ absorptionProb N p r s a b - 1) hp0
      (fun a b ha' hb hab ↦ by
        have := ha.interior a b ha' hb hab
        linear_combination this)
      (fun a b hab hb ↦ by simpa using (hbd a b hab hb).2) ℓ m hlm
    linarith

/-- **The absorption probabilities sum to one.** For `p ≥ 0`, `N ≥ 1` and `(ℓ, m) ∈ S_N`,
`h^{(0,0)}_{(ℓ,m)} + ∑_{r=0}^{N} h^{(r,N-r)}_{(ℓ,m)} = 1`: the chain is absorbed at exactly one
target of `A = {(0, 0)} ∪ {(r, N - r) | 0 ≤ r ≤ N}`. -/
theorem absorptionProb_add_sum (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 0 ≤ p) {ℓ m : ℕ}
    (hlm : ℓ + m ≤ N) :
    absorptionProb N p 0 0 ℓ m + ∑ r ∈ range (N + 1), absorptionProb N p r (N - r) ℓ m = 1 := by
  set H : ℕ → ℕ → ℝ := fun a b ↦
    absorptionProb N p 0 0 a b + ∑ r ∈ range (N + 1), absorptionProb N p r (N - r) a b
  have hz := eq_zero_of_harmonic (N := N) (d := fun a b ↦ H a b - 1) hp
    (fun a b ha hb hab ↦ by
      have e0 := (absorptionProb_spec N hp 0 0).interior a b ha hb hab
      have es : ∀ r ∈ range (N + 1), ((a : ℝ) + b) * (1 + p) * absorptionProb N p r (N - r) a b =
          a * absorptionProb N p r (N - r) (a + 1) b +
          a * p * absorptionProb N p r (N - r) (a - 1) b +
          b * absorptionProb N p r (N - r) a (b + 1) +
          b * p * absorptionProb N p r (N - r) a (b - 1) := fun r _ ↦
        (absorptionProb_spec N hp r (N - r)).interior a b ha hb hab
      have esum := sum_congr rfl es
      simp only [← mul_sum, sum_add_distrib] at esum
      simp only [H]
      linear_combination e0 + esum)
    (fun a b hab hb ↦ by
      simp only [H, sub_eq_zero]
      have hN0 : N ≠ 0 := by omega
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · rw [(absorptionProb_spec N hp 0 0).left b (by omega),
          sum_congr rfl fun r _ ↦ (absorptionProb_spec N hp r (N - r)).left b (by omega)]
        rw [sum_eq_single 0 (fun r hr hr0 ↦ by
            have : (r, N - r) ≠ (0, N) := by simp [hr0]
            have : (r, N - r) ≠ (0, 0) := by simp [hr0]
            simp_all) (by simp)]
        simp [Ne.symm hN0]
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · rw [(absorptionProb_spec N hp 0 0).bottom a (by omega),
          sum_congr rfl fun r _ ↦ (absorptionProb_spec N hp r (N - r)).bottom a (by omega)]
        rw [sum_eq_single N (fun r hr hrN ↦ by
            have h1 : (r, N - r) ≠ (N, 0) := by simp [hrN]
            have h2 : (r, N - r) ≠ (0, 0) := by
              intro h
              simp only [Prod.mk.injEq] at h
              simp only [mem_range] at hr
              omega
            simp [h1, h2]) (by simp)]
        simp [Ne.symm hN0]
      obtain rfl : b = N - a := by omega
      rw [(absorptionProb_spec N hp 0 0).diagonal a ha0 (by omega),
        sum_congr rfl fun r _ ↦ (absorptionProb_spec N hp r (N - r)).diagonal a ha0
          (by omega)]
      rw [sum_eq_single a (fun r hr hra ↦ by simp [hra]) (by simp; omega)]
      have : ((0 : ℕ), (0 : ℕ)) ≠ (a, N - a) := by simp; omega
      simp [this]) ℓ m hlm
  simpa [H, sub_eq_zero] using hz

/-- **The absorption probabilities sum to one over `A`.** For `p ≥ 0`, `N ≥ 1` and
`(ℓ, m) ∈ S_N`, `∑_{(r,s) ∈ A} h^{(r,s)}_{(ℓ,m)} = 1`, where
`A = {(0, 0)} ∪ {(r, s) | r + s = N}` (`absorbingTargets`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), and Appendix
B. -/
theorem sum_absorbingTargets_absorptionProb (N : ℕ) (hN : 1 ≤ N) {p : ℝ} (hp : 0 ≤ p) {ℓ m : ℕ}
    (hlm : ℓ + m ≤ N) :
    ∑ x ∈ absorbingTargets N, absorptionProb N p x.1 x.2 ℓ m = 1 := by
  rw [absorbingTargets, sum_insert, sum_image]
  · exact absorptionProb_add_sum N hN hp hlm
  · intro a _ b _ hab
    simpa using congrArg Prod.fst hab
  · simp only [mem_image, mem_range, Prod.mk.injEq, not_exists, not_and]
    omega

/-- **The fixed-size spectrum sum** `∑_{k=1}^{N-1} (1 - p^{N-k}) h^{(j,N-j)}_{(1,k)}` of eq. (22),
with `h = absorptionProb N p`. For `N ≥ 2`, `1 ≤ j ≤ N` and `p = p₀`, the expected fixed-size
spectrum `E[S_j(τ_N) | τ_N < ∞]` is `(w / q₀)` times it (Proposition 2(2)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(2), eq. (22). -/
noncomputable def fixedSizeSpectrum (N : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (N - 1), (1 - p ^ (N - k)) * absorptionProb N p j (N - j) 1 k


/-! ### No cell death: the Pólya urn -/

open scoped Nat

/-- The ratio `(a + b + 1)! / (a! b!)`. -/
private noncomputable def polyaRatio (a b : ℕ) : ℝ := ((a + b + 1)! : ℝ) / ((a ! : ℝ) * (b ! : ℝ))

private lemma succ_mul_polyaRatio_left (a b : ℕ) :
    ((a : ℝ) + 1) * polyaRatio (a + 1) b = ((a : ℝ) + b + 2) * polyaRatio a b := by
  unfold polyaRatio
  rw [show a + 1 + b + 1 = (a + b + 1) + 1 by ring, Nat.factorial_succ (a + b + 1),
    Nat.factorial_succ a]
  push_cast
  have h1 : (a ! : ℝ) ≠ 0 := by positivity
  have h2 : (b ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma succ_mul_polyaRatio_right (a b : ℕ) :
    ((b : ℝ) + 1) * polyaRatio a (b + 1) = ((a : ℝ) + b + 2) * polyaRatio a b := by
  unfold polyaRatio
  rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.factorial_succ (a + b + 1),
    Nat.factorial_succ b]
  push_cast
  have h1 : (a ! : ℝ) ≠ 0 := by positivity
  have h2 : (b ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The absorption probabilities of the Pólya urn: without cell death, from `(ℓ, m)` with
`1 ≤ ℓ ≤ r` and `m ≥ 1`, the chain is absorbed at `(r, N - r)` with probability
`C(N - ℓ - m, r - ℓ) · ((r-1)! (N-r-1)! / (N-1)!) · ((ℓ+m-1)! / ((ℓ-1)! (m-1)!))`. -/
private noncomputable def polya (N r ℓ m : ℕ) : ℝ :=
  if 1 ≤ ℓ ∧ 1 ≤ m ∧ ℓ ≤ r then
    ((N - ℓ - m).choose (r - ℓ) : ℝ) * (((r - 1)! : ℝ) * ((N - r - 1)! : ℝ) / ((N - 1)! : ℝ)) *
      polyaRatio (ℓ - 1) (m - 1)
  else 0

private lemma polya_isFixedSizeHarmonic {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N - 1) :
    IsFixedSizeHarmonic N 0 r (N - r) (polya N r) := by
  refine ⟨fun ℓ m hl hm hlm ↦ ?_, fun ℓ hℓ ↦ ?_, fun m hm ↦ ?_, fun ℓ hl hlN ↦ ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
    set K : ℝ := ((r - 1)! : ℝ) * ((N - r - 1)! : ℝ) / ((N - 1)! : ℝ)
    obtain ⟨n, hn⟩ : ∃ n, N - (a + 1) - (b + 1) = n + 1 := ⟨N - (a + 1) - (b + 1) - 1, by omega⟩
    have hn1 : N - (a + 1 + 1) - (b + 1) = n := by omega
    have hn2 : N - (a + 1) - (b + 1 + 1) = n := by omega
    simp only [Nat.cast_add, Nat.cast_one, add_zero, mul_zero, zero_mul, mul_one]
    rcases lt_trichotomy (a + 1) r with h | h | h
    · obtain ⟨c, hc⟩ : ∃ c, r - (a + 1) = c + 1 := ⟨r - (a + 1) - 1, by omega⟩
      have hc1 : r - (a + 1 + 1) = c := by omega
      have e1 : polya N r (a + 1) (b + 1) = ((n + 1).choose (c + 1) : ℝ) * K * polyaRatio a b := by
        simp [polya, show a + 1 ≤ r by omega, hn, hc, K]
      have e2 : polya N r (a + 1 + 1) (b + 1) = (n.choose c : ℝ) * K * polyaRatio (a + 1) b := by
        simp [polya, show a + 1 + 1 ≤ r by omega, hn1, hc1, K]
      have e3 : polya N r (a + 1) (b + 1 + 1) =
          (n.choose (c + 1) : ℝ) * K * polyaRatio a (b + 1) := by
        simp [polya, show a + 1 ≤ r by omega, hn2, hc, K]
      rw [e1, e2, e3, Nat.choose_succ_succ']
      have l1 := succ_mul_polyaRatio_left a b
      have l2 := succ_mul_polyaRatio_right a b
      push_cast
      linear_combination (-(n.choose c : ℝ) * K) * l1 + (-(n.choose (c + 1) : ℝ) * K) * l2
    · have hc : r - (a + 1) = 0 := by omega
      have e1 : polya N r (a + 1) (b + 1) = K * polyaRatio a b := by
        simp [polya, show a + 1 ≤ r by omega, hc, K]
      have e2 : polya N r (a + 1 + 1) (b + 1) = 0 := by
        simp [polya, show ¬ a + 1 + 1 ≤ r by omega]
      have e3 : polya N r (a + 1) (b + 1 + 1) = K * polyaRatio a (b + 1) := by
        simp [polya, show a + 1 ≤ r by omega, hc, K]
      rw [e1, e2, e3]
      have l2 := succ_mul_polyaRatio_right a b
      linear_combination (-K) * l2
    · have e1 : polya N r (a + 1) (b + 1) = 0 := by simp [polya, show ¬ a + 1 ≤ r by omega]
      have e2 : polya N r (a + 1 + 1) (b + 1) = 0 := by
        simp [polya, show ¬ a + 1 + 1 ≤ r by omega]
      have e3 : polya N r (a + 1) (b + 1 + 1) = 0 := by simp [polya, show ¬ a + 1 ≤ r by omega]
      rw [e1, e2, e3]
      ring
  · have h1 : (r, N - r) ≠ (N, 0) := by simp; omega
    have h2 : (r, N - r) ≠ (0, 0) := by simp; omega
    simp [polya, h1, h2]
  · have h1 : (r, N - r) ≠ (0, N) := by simp; omega
    have h2 : (r, N - r) ≠ (0, 0) := by simp; omega
    simp [polya, h1, h2]
  · by_cases hlr : ℓ = r
    · subst hlr
      have hK : ((ℓ - 1)! : ℝ) * ((N - ℓ - 1)! : ℝ) / ((N - 1)! : ℝ) *
          polyaRatio (ℓ - 1) (N - ℓ - 1) = 1 := by
        unfold polyaRatio
        rw [show ℓ - 1 + (N - ℓ - 1) + 1 = N - 1 by omega]
        have h1 : ((ℓ - 1)! : ℝ) ≠ 0 := by positivity
        have h2 : ((N - ℓ - 1)! : ℝ) ≠ 0 := by positivity
        have h3 : ((N - 1)! : ℝ) ≠ 0 := by positivity
        field_simp
      simp only [polya, hl, le_refl, and_true, show 1 ≤ N - ℓ by omega,
        show N - ℓ - (N - ℓ) = 0 by omega, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul,
        ↓reduceIte, hK]
    · have h1 : (r, N - r) ≠ (ℓ, N - ℓ) := by simp; omega
      by_cases hle : ℓ ≤ r
      · have hz : Nat.choose 0 (r - ℓ) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [polya, h1, hz]
      · simp [polya, h1, hle]

/-- `∑_{k=0}^{M} C(M - k, c) = C(M + 1, c + 1)` (the hockey-stick identity, reflected). -/
private lemma sum_range_choose_sub (M c : ℕ) :
    ∑ k ∈ range (M + 1), (M - k).choose c = (M + 1).choose (c + 1) := by
  induction M with
  | zero => simp [Nat.choose_succ_succ']
  | succ M ih =>
    rw [sum_range_succ', Nat.choose_succ_succ' (M + 1) c, ← ih]
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    ring

/-- `∑_{k=0}^{M} k C(M - k, c) = C(M + 1, c + 2)`. -/
private lemma sum_range_mul_choose_sub (M c : ℕ) :
    ∑ k ∈ range (M + 1), k * (M - k).choose c = (M + 1).choose (c + 2) := by
  induction M with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < c + 2 by omega)]
  | succ M ih =>
    rw [sum_range_succ', Nat.choose_succ_succ' (M + 1) (c + 1), ← ih, ← sum_range_choose_sub]
    simp only [Nat.add_sub_add_right, zero_mul, add_zero, add_mul, one_mul, sum_add_distrib]
    ring

/-- **The fixed-size spectrum without cell death.** For `p = 0` and `1 ≤ j ≤ N - 1`,
`∑_{k=1}^{N-1} (1 - 0^{N-k}) h^{(j,N-j)}_{(1,k)} = N / (j (j+1))`, so the expected fixed-size
spectrum of eq. (22) is `(w / q₀) N / (j (j+1)) = w N / (j (j+1))`: the exact `1/j²` law. (The
source states it for `2 ≤ j ≤ N - 1`, citing the skeleton law of eq. (14), whose correction term
`w p₀ / q₀` at `j = 1` also vanishes for `p₀ = 0`.)

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1 (the case
`p₀ = 0` of Proposition 2(2)) and Proposition 1(2), eq. (14). -/
theorem fixedSizeSpectrum_zero {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    fixedSizeSpectrum N 0 j = N / ((j : ℝ) * (j + 1)) := by
  have hN : 2 ≤ N := by omega
  have hpol := polya_isFixedSizeHarmonic hj hjN
  have hterm : ∀ k ∈ Icc 1 (N - 1), (1 - (0 : ℝ) ^ (N - k)) * absorptionProb N 0 j (N - j) 1 k =
      ((N - 1 - k).choose (j - 1) : ℝ) * k *
        (((j - 1)! : ℝ) * ((N - j - 1)! : ℝ) / ((N - 1)! : ℝ)) := by
    intro k hk
    rw [mem_Icc] at hk
    rw [← eq_absorptionProb le_rfl hpol (by omega), zero_pow (by omega), sub_zero, one_mul]
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    simp only [polya, le_refl, hj, and_true, show 1 ≤ b + 1 by omega, ↓reduceIte,
      Nat.sub_self, Nat.add_sub_cancel]
    unfold polyaRatio
    rw [show N - 1 - (b + 1) = N - 1 - (b + 1) by rfl, show 0 + b + 1 = b + 1 by ring,
      Nat.factorial_succ b]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
    push_cast
    have : (b ! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [fixedSizeSpectrum, sum_congr rfl hterm, ← sum_mul]
  have hrange : ∑ k ∈ Icc 1 (N - 1), ((N - 1 - k).choose (j - 1) : ℝ) * k =
      ((N - 1 + 1).choose (j - 1 + 2) : ℝ) := by
    rw [← sum_range_mul_choose_sub, sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    push_cast
    simp only [zero_mul, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
    ring
  rw [hrange]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := Nat.choose_mul_factorial_mul_factorial (show i + 2 ≤ M + 1 by omega)
  rw [show M + 1 - (i + 2) = M - i - 1 by omega, Nat.factorial_succ (i + 1),
    Nat.factorial_succ i, Nat.factorial_succ M] at h
  have hR : ((M + 1).choose (i + 2) : ℝ) * (((i : ℝ) + 1 + 1) * (((i : ℝ) + 1) * (i ! : ℝ))) *
      ((M - i - 1)! : ℝ) = ((M : ℝ) + 1) * (M ! : ℝ) := by
    exact_mod_cast h
  simp only [Nat.add_sub_cancel, show M + 1 - (i + 1) - 1 = M - i - 1 by omega]
  push_cast
  have h1 : (i ! : ℝ) ≠ 0 := by positivity
  have h2 : ((M - i - 1)! : ℝ) ≠ 0 := by positivity
  have h3 : (M ! : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination hR

end Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
