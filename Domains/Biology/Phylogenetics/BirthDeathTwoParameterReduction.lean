/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The two-parameter reduction of sampled birth–death tree densities

A birth–death process with birth rate `λ > 0`, death rate `μ ≥ 0`, started from one lineage
and stopped after time `t₀`, in which each extant individual is sampled independently with
probability `ρ ∈ (0,1]`. With `r = λ − μ`, T. Stadler and M. Steel write the probabilities
that a lineage has one, respectively at least one, sampled descendant after time `t` as

`p₁₁(t) = ρ r² e^{−rt} / D(t)²`,  `1 − p₀(t) = ρ r / D(t)`,

where `D(t) = ρλ + (λ(1−ρ) − μ) e^{−rt}`, and `q(t) = ρ(1 − e^{−rt}) / D(t)`, so that
`pₙ = p₁₁ (λq)^{n−1}` is the probability of exactly `n ≥ 2` sampled descendants.

The reparametrization `λ' = ρλ`, `μ' = μ − λ(1−ρ)` has `λ' − μ' = r`, and `D(t)` is already
`λ' − μ' e^{−rt}` in these coordinates; the reconstructed-tree densities therefore depend on
`(λ, μ, ρ)` only through `(λ', μ')`.

## Main definitions

* `denom`, `p11`, `oneMinusP0`, `q`, `pn`: the quantities above.
* `lamP`, `muP`: the reparametrization.
* `redDenom`, `redP11`, `redOneMinusP0`, `redQ`: their forms in the `(λ', μ')` coordinates
  (equal to `λ` times the originals, which is the combination that reduces).
* `treeDensityStem`, `condStemDensity`: the reconstructed-tree density and its conditioning
  on at least one sampled tip.

## Main results

* `denom_eq_red`: `D(t) = λ' − μ' e^{−rt}`.
* `lam_mul_p11_eq`, `lam_mul_oneMinusP0_eq`, `lam_mul_q_eq`, `lam_mul_pn_eq`: `λ p₁₁`,
  `λ(1−p₀)`, `λq` and `λ pₙ` depend on `(λ, μ, ρ)` only through `(λ', μ')`.
* `condStemDensity_eq_of_reparam`: the conditioned stem density depends only on `(λ', μ')`
  (Theorem 5).
* `waugh_oneMinusP0`, `waugh_p0tilde`, `waugh_qtilde`, `waugh_pntilde`: the four Waugh
  interchange symmetries in the `(λ', μ')` coordinates (Theorem 4).
* `exists_equivalent_triple`, `exists_completeSampling_iff`: the equivalent-triple criterion
  (Theorems 7–8) and the complete-sampling corollary (Corollaries 9–10).

Items 2–4 and the stem-age, at-least-one-tip part of item 1 are proved here; the page's other
conditionings of item 1, the critical case `λ = μ` and its remark on the unconditioned density
are not stated.

## References

* T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
  phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
  <https://doi.org/10.1093/sysbio/syz039>, Theorem 2, Lemma 3, Theorems 4, 5, 7 and 8,
  Corollaries 9–10.
-/

open Real

@[expose] public section

namespace Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

/-- **The denominator** `D(t) = ρλ + (λ(1−ρ) − μ) e^{−rt}` with `r = λ − μ`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def denom (lam mu rho t : ℝ) : ℝ :=
  rho * lam + (lam * (1 - rho) - mu) * Real.exp (-((lam - mu) * t))

/-- **The probability `p₁₁(t)`** that a lineage has exactly one sampled descendant after
time `t` (for `λ ≠ μ`; at `λ = μ` the denominator vanishes and the closed form is not the
critical-case formula).

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def p11 (lam mu rho t : ℝ) : ℝ :=
  rho * (lam - mu) ^ 2 * Real.exp (-((lam - mu) * t)) / denom lam mu rho t ^ 2

/-- **The probability `1 − p₀(t)`** that a lineage has at least one sampled descendant
(for `λ ≠ μ`).

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def oneMinusP0 (lam mu rho t : ℝ) : ℝ :=
  rho * (lam - mu) / denom lam mu rho t

/-- **The quantity `q(t) = ρ(1 − e^{−rt}) / D(t)`** (for `λ ≠ μ`).

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def q (lam mu rho t : ℝ) : ℝ :=
  rho * (1 - Real.exp (-((lam - mu) * t))) / denom lam mu rho t

/-- **The probability `pₙ(t) = p₁₁ (λq)^{n−1}`** of exactly `n ≥ 1` sampled descendants, with
`p₁ = p₁₁` (for `λ ≠ μ`; `n = 0` is not meaningful).

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def pn (lam mu rho t : ℝ) (n : ℕ) : ℝ :=
  p11 lam mu rho t * (lam * q lam mu rho t) ^ (n - 1)

/-- **The reparametrized birth rate** `λ' = ρλ`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, the substitution before
Theorem 4. -/
def lamP (rho lam : ℝ) : ℝ := rho * lam

/-- **The reparametrized death rate** `μ' = μ − λ(1−ρ)`, possibly negative.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, the substitution before
Theorem 4. -/
def muP (lam mu rho : ℝ) : ℝ := mu - lam * (1 - rho)

/-- **The denominator in the reparametrized coordinates** `A − B e^{−(A−B)t}`. -/
noncomputable def redDenom (A B t : ℝ) : ℝ := A - B * Real.exp (-((A - B) * t))

/-- **`λ p₁₁` in the reparametrized coordinates**: `A (A−B)² e^{−(A−B)t} / (A − B e^{−(A−B)t})²`. -/
noncomputable def redP11 (A B t : ℝ) : ℝ :=
  A * (A - B) ^ 2 * Real.exp (-((A - B) * t)) / redDenom A B t ^ 2

/-- **`λ(1−p₀)` in the reparametrized coordinates**: `A (A−B) / (A − B e^{−(A−B)t})`. -/
noncomputable def redOneMinusP0 (A B t : ℝ) : ℝ := A * (A - B) / redDenom A B t

/-- **`λq` in the reparametrized coordinates**: `A (1 − e^{−(A−B)t}) / (A − B e^{−(A−B)t})`. -/
noncomputable def redQ (A B t : ℝ) : ℝ :=
  A * (1 - Real.exp (-((A - B) * t))) / redDenom A B t

/-- **The denominator is already in the reparametrized coordinates**: `D(t) = λ' − μ' e^{−rt}`,
because `ρλ = λ'`, `λ(1−ρ) − μ = −μ'` and `r = λ − μ = λ' − μ'`. -/
theorem denom_eq_red (lam mu rho t : ℝ) :
    denom lam mu rho t = redDenom (lamP rho lam) (muP lam mu rho) t := by
  unfold denom redDenom lamP muP
  have hr : lam - mu = rho * lam - (mu - lam * (1 - rho)) := by ring
  rw [← hr]; ring

/-- **`λ p₁₁` depends only on `(λ', μ')`.** -/
theorem lam_mul_p11_eq (lam mu rho t : ℝ) :
    lam * p11 lam mu rho t = redP11 (lamP rho lam) (muP lam mu rho) t := by
  unfold p11 redP11
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  congr 1
  ring

/-- **`λ(1−p₀)` depends only on `(λ', μ')`.** -/
theorem lam_mul_oneMinusP0_eq (lam mu rho t : ℝ) :
    lam * oneMinusP0 lam mu rho t = redOneMinusP0 (lamP rho lam) (muP lam mu rho) t := by
  unfold oneMinusP0 redOneMinusP0
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  congr 1
  ring

/-- **`λq` depends only on `(λ', μ')`.** -/
theorem lam_mul_q_eq (lam mu rho t : ℝ) :
    lam * q lam mu rho t = redQ (lamP rho lam) (muP lam mu rho) t := by
  unfold q redQ
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  ring_nf

/-- **`λ pₙ` depends only on `(λ', μ')`**, since it is `(λ p₁₁)(λq)^{n−1}`. -/
theorem lam_mul_pn_eq (lam mu rho t : ℝ) (n : ℕ) :
    lam * pn lam mu rho t n =
      redP11 (lamP rho lam) (muP lam mu rho) t *
        (redQ (lamP rho lam) (muP lam mu rho) t) ^ (n - 1) := by
  unfold pn
  rw [← lam_mul_q_eq, ← lam_mul_p11_eq]
  ring


/-- **The unconditioned stem reconstructed-tree density** `p₁₁(t₀) ∏ᵢ λ p₁₁(tᵢ)` on the
branching times `ts`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2 (the density
`f(𝒯 ∣ L(t₀) = 1)`). -/
noncomputable def treeDensityStem (lam mu rho t0 : ℝ) (ts : List ℝ) : ℝ :=
  p11 lam mu rho t0 * (ts.map (fun ti => lam * p11 lam mu rho ti)).prod

/-- **The stem density conditioned on at least one sampled tip**, dividing by the survival
probability `1 − p₀(t₀)`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 5 (the table of
conditioned densities). -/
noncomputable def condStemDensity (lam mu rho t0 : ℝ) (ts : List ℝ) : ℝ :=
  treeDensityStem lam mu rho t0 ts / oneMinusP0 lam mu rho t0


/-- **The reparametrization preserves the net rate**: `λ' − μ' = λ − μ`. -/
theorem lamP_sub_muP (lam mu rho : ℝ) : lamP rho lam - muP lam mu rho = lam - mu := by
  unfold lamP muP; ring


/-! ### The conditioned density reduction and the identifiability corollaries -/

/-- **The conditioned stem density in the reparametrized coordinates.** For `λ ≠ 0` it is a
function of `(λ', μ')` alone: the single-tip factor `redP11/redOneMinusP0` at the stem age
times the product of `redP11` at the branching times.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Lemma 3 and Theorem 5;
composed here from the reduction identities. -/
theorem condStemDensity_eq_red {lam mu rho t0 : ℝ} (hlam : lam ≠ 0) (ts : List ℝ) :
    condStemDensity lam mu rho t0 ts =
      redP11 (lamP rho lam) (muP lam mu rho) t0 /
          redOneMinusP0 (lamP rho lam) (muP lam mu rho) t0 *
        (ts.map (fun ti => redP11 (lamP rho lam) (muP lam mu rho) ti)).prod := by
  have hratio : p11 lam mu rho t0 / oneMinusP0 lam mu rho t0 =
      redP11 (lamP rho lam) (muP lam mu rho) t0 /
        redOneMinusP0 (lamP rho lam) (muP lam mu rho) t0 := by
    rw [← lam_mul_p11_eq, ← lam_mul_oneMinusP0_eq, mul_div_mul_left _ _ hlam]
  have hmap : (ts.map (fun ti => lam * p11 lam mu rho ti)) =
      (ts.map (fun ti => redP11 (lamP rho lam) (muP lam mu rho) ti)) :=
    List.map_congr_left (fun ti _ => lam_mul_p11_eq lam mu rho ti)
  unfold condStemDensity treeDensityStem
  rw [hmap, mul_div_right_comm, hratio]

/-- **The conditioned stem density depends on `(λ, μ, ρ)` only through `(λ', μ')`** (Theorem 5):
two parameter triples with the same reparametrized pair, and positive birth rates, give the
same stem density conditioned on at least one sampled tip.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Lemma 3 and Theorem 5. -/
theorem condStemDensity_eq_of_reparam {lam₁ mu₁ rho₁ lam₂ mu₂ rho₂ : ℝ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) -- nonzero birth rates
    (hlamEq : lamP rho₁ lam₁ = lamP rho₂ lam₂)
    (hmuEq : muP lam₁ mu₁ rho₁ = muP lam₂ mu₂ rho₂)
    (t0 : ℝ) (ts : List ℝ) :
    condStemDensity lam₁ mu₁ rho₁ t0 ts = condStemDensity lam₂ mu₂ rho₂ t0 ts := by
  rw [condStemDensity_eq_red hlam₁, condStemDensity_eq_red hlam₂, hlamEq, hmuEq]

/-- **Equivalent triples** (Theorems 7–8). For every target sampling fraction `ρ̂ ∈ (0,1]`
below the stated bound there is a triple `(λ̂, μ̂)` with `λ̂ > 0`, `μ̂ ≥ 0` and the same
`(λ', μ')`, so (with `condStemDensity_eq_of_reparam`) the conditioned stem densities then agree.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorems 7 and 8. -/
theorem exists_equivalent_triple {lam mu rho : ℝ}
    (hlam : 0 < lam) (_hmu : 0 ≤ mu) -- `μ ≥ 0`: model standing assumption, unused here
    (hrho : rho ∈ Set.Ioc (0 : ℝ) 1)
    {rhat : ℝ} (hrhat : rhat ∈ Set.Ioc (0 : ℝ) 1)
    (hbound : mu / lam < 1 → rhat ≤ rho / (1 - mu / lam)) :
    ∃ lhat mhat : ℝ, 0 < lhat ∧ 0 ≤ mhat ∧
      lamP rhat lhat = lamP rho lam ∧ muP lhat mhat rhat = muP lam mu rho := by
  obtain ⟨hrho0, _⟩ := hrho
  obtain ⟨hrhat0, _⟩ := hrhat
  refine ⟨rho * lam / rhat, mu - lam + rho * lam / rhat, by positivity, ?_, ?_, ?_⟩
  · -- μ̂ ≥ 0
    rcases lt_or_ge (mu / lam) 1 with hlt | hge
    · have h1pos : (0 : ℝ) < 1 - mu / lam := by linarith
      have hlmu : (0 : ℝ) < lam - mu := by
        rw [div_lt_one hlam] at hlt; linarith
      have hbb : rhat ≤ rho * lam / (lam - mu) := by
        have heq : rho / (1 - mu / lam) = rho * lam / (lam - mu) := by
          rw [show (1 : ℝ) - mu / lam = (lam - mu) / lam by field_simp, div_div_eq_mul_div]
        calc rhat ≤ rho / (1 - mu / lam) := hbound hlt
          _ = rho * lam / (lam - mu) := heq
      rw [le_div_iff₀ hlmu] at hbb
      have hkey : lam - mu ≤ rho * lam / rhat := by
        rw [le_div_iff₀ hrhat0]; nlinarith [hbb]
      linarith
    · have hml : lam ≤ mu := by
        have h2 : (1 : ℝ) ≤ mu / lam := hge
        rw [le_div_iff₀ hlam] at h2; linarith
      have : (0 : ℝ) ≤ rho * lam / rhat := by positivity
      linarith
  · unfold lamP; field_simp
  · unfold muP; field_simp; ring

/-- **The complete-sampling criterion** (Corollaries 9–10). With `μ/λ < 1`, a sampled
birth–death model has an equivalent complete-sampling model (`ρ̂ = 1`) iff `μ/λ ≥ 1 − ρ`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Corollaries 9 and 10. -/
theorem exists_completeSampling_iff {lam mu rho : ℝ}
    (hlam : 0 < lam) (_hmu : 0 ≤ mu) -- `μ ≥ 0`: model standing assumption, unused here
    (hrho : rho ∈ Set.Ioc (0 : ℝ) 1)
    (_hsub : mu / lam < 1) :
    (∃ lhat mhat : ℝ, 0 < lhat ∧ 0 ≤ mhat ∧
        lamP 1 lhat = lamP rho lam ∧ muP lhat mhat 1 = muP lam mu rho) ↔
      1 - rho ≤ mu / lam := by
  have hle : (0 ≤ mu - lam * (1 - rho)) ↔ (1 - rho ≤ mu / lam) := by
    rw [le_div_iff₀ hlam]; constructor <;> intro h <;> nlinarith [h]
  obtain ⟨hrho0, _⟩ := hrho
  constructor
  · rintro ⟨lhat, mhat, _, hmhat, _, hmuEq⟩
    have hval : mhat = mu - lam * (1 - rho) := by
      have := hmuEq; unfold muP at this; simpa using this
    rw [← hle]; rw [hval] at hmhat; exact hmhat
  · intro h
    rw [← hle] at h
    exact ⟨rho * lam, mu - lam * (1 - rho), by positivity, h, by unfold lamP; ring,
      by unfold muP; ring⟩

/-! ### The tilde quantities and Waugh's interchange symmetries -/

/-- **`p̃₀ = (1 − p₀)/ρ`** in the reparametrized coordinates, `redOneMinusP0 A B t / A`. -/
noncomputable def p0tilde (A B t : ℝ) : ℝ := redOneMinusP0 A B t / A

/-- **`q̃ = q/ρ`** in the reparametrized coordinates, `redQ A B t / A`. -/
noncomputable def qtilde (A B t : ℝ) : ℝ := redQ A B t / A

/-- **`p̃ₙ = pₙ/ρ`** in the reparametrized coordinates. -/
noncomputable def pntilde (A B t : ℝ) (n : ℕ) : ℝ :=
  redP11 A B t * redQ A B t ^ (n - 1) / A

/-- The exponential with the arguments swapped is the reciprocal. -/
private theorem exp_swap (A B t : ℝ) :
    Real.exp (-((B - A) * t)) = (Real.exp (-((A - B) * t)))⁻¹ := by
  rw [← Real.exp_neg]; ring_nf

/-- **Waugh symmetry, the survival form** (Theorem 4): `λ'(1 − p̃₀(λ',μ')) = μ'(1 − p̃₀(μ',λ'))`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 4
(Waugh's interchange symmetry, transported to the `(λ', μ')` coordinates). -/
theorem waugh_oneMinusP0 {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) :
    A * (1 - p0tilde A B t) = B * (1 - p0tilde B A t) := by
  have hd : A - B * Real.exp (-((A - B) * t)) ≠ 0 := hden
  unfold p0tilde redOneMinusP0 redDenom
  rw [exp_swap A B t]
  obtain ⟨E, hEpos, hEeq⟩ : ∃ E : ℝ, 0 < E ∧ Real.exp (-((A - B) * t)) = E :=
    ⟨_, Real.exp_pos _, rfl⟩
  rw [hEeq] at hd ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hBA : B * E - A ≠ 0 := fun h => hd (by linarith)
  have hBA' : B - A * E⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hBA; field_simp at h ⊢; linarith
  field_simp
  ring

/-- **Waugh symmetry, the exponential form** (Theorem 4):
`p̃₀(λ',μ') = p̃₀(μ',λ')·e^{(λ'−μ')t}`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 4. -/
theorem waugh_p0tilde {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) :
    p0tilde A B t = p0tilde B A t * Real.exp ((A - B) * t) := by
  have hd : A - B * Real.exp (-((A - B) * t)) ≠ 0 := hden
  have hexp : Real.exp ((A - B) * t) = (Real.exp (-((A - B) * t)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  unfold p0tilde redOneMinusP0 redDenom
  rw [exp_swap A B t, hexp]
  obtain ⟨E, hEpos, hEeq⟩ : ∃ E : ℝ, 0 < E ∧ Real.exp (-((A - B) * t)) = E :=
    ⟨_, Real.exp_pos _, rfl⟩
  rw [hEeq] at hd ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hBA : B * E - A ≠ 0 := fun h => hd (by linarith)
  have hBA' : B - A * E⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hBA; field_simp at h ⊢; linarith
  field_simp
  ring

/-- **Waugh symmetry, the `q̃` form** (Theorem 4): `q̃` is symmetric in `(λ', μ')`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 4. -/
theorem waugh_qtilde {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) :
    qtilde A B t = qtilde B A t := by
  have hd : A - B * Real.exp (-((A - B) * t)) ≠ 0 := hden
  unfold qtilde redQ redDenom
  rw [exp_swap A B t]
  obtain ⟨E, hEpos, hEeq⟩ : ∃ E : ℝ, 0 < E ∧ Real.exp (-((A - B) * t)) = E :=
    ⟨_, Real.exp_pos _, rfl⟩
  rw [hEeq] at hd ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hd1 : A - B * E ≠ 0 := hd
  have hd2 : B - A * E⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hd1; field_simp at h; nlinarith [h, hEpos]
  have g1 : A - E * B ≠ 0 := by rw [mul_comm]; exact hd1
  have g3 : E * B - A ≠ 0 := fun h => hd1 (by linarith)
  have g4 : B * E - A ≠ 0 := fun h => hd1 (by linarith)
  field_simp [hEne, hd1, hd2, g1, g3, g4]
  ring

/-- The `p̃₁₁`-ratio is also symmetric: `redP11 A B t / A = redP11 B A t / B`. -/
private theorem redP11_div_symm {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) :
    redP11 A B t / A = redP11 B A t / B := by
  have hd : A - B * Real.exp (-((A - B) * t)) ≠ 0 := hden
  unfold redP11 redDenom
  rw [exp_swap A B t]
  obtain ⟨E, hEpos, hEeq⟩ : ∃ E : ℝ, 0 < E ∧ Real.exp (-((A - B) * t)) = E :=
    ⟨_, Real.exp_pos _, rfl⟩
  rw [hEeq] at hd ⊢
  have hEne : E ≠ 0 := hEpos.ne'
  have hBA : B * E - A ≠ 0 := fun h => hd (by linarith)
  have hBA' : B - A * E⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hBA; field_simp at h ⊢; linarith
  field_simp
  ring

/-- The cross identity `B · redQ(A,B) = A · redQ(B,A)`, the `λ'q̃` symmetry cleared. -/
private theorem redQ_cross {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) :
    B * redQ A B t = A * redQ B A t := by
  have h := waugh_qtilde hA hB hden
  unfold qtilde at h
  rw [div_eq_div_iff hA hB] at h
  linarith [h]

/-- **Waugh symmetry, the `p̃ₙ` form** (Theorem 4):
`(μ')^{n−1} p̃ₙ(λ',μ') = (λ')^{n−1} p̃ₙ(μ',λ')`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 4. -/
theorem waugh_pntilde {A B t : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hden : redDenom A B t ≠ 0) (n : ℕ) :
    B ^ (n - 1) * pntilde A B t n = A ^ (n - 1) * pntilde B A t n := by
  have hp11 : redP11 A B t / A = redP11 B A t / B := redP11_div_symm hA hB hden
  have hcross : B * redQ A B t = A * redQ B A t := redQ_cross hA hB hden
  have hpow : (B * redQ A B t) ^ (n - 1) = (A * redQ B A t) ^ (n - 1) := by rw [hcross]
  have hlhs : B ^ (n - 1) * pntilde A B t n =
      (redP11 A B t / A) * (B * redQ A B t) ^ (n - 1) := by
    unfold pntilde; rw [mul_pow]; ring
  have hrhs : A ^ (n - 1) * pntilde B A t n =
      (redP11 B A t / B) * (A * redQ B A t) ^ (n - 1) := by
    unfold pntilde; rw [mul_pow]; ring
  rw [hlhs, hrhs, hp11, hpow]

end Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction
