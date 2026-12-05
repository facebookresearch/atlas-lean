/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cross-hazard proportionality classes in age-period-cohort models

A Lexis diagram has age groups `a ∈ {1, …, A}` and calendar periods `p ∈ {1, …, P}`; the birth
cohort of the cell `(a, p)` is `c = p - a`, an integer with `1 - A ≤ c ≤ P - 1`. A hazard rate
`ℓ`, with `ℓ a p` the rate in age group `a` and period `p`, follows an age-period-cohort model
(`APCModel`, `FollowsAPCModel`) when at every cell of the diagram it is positive and
`log ℓ(a, p) = μ + α(a) + π(p) + γ(p - a)`, with an intercept `μ` and age, period and cohort
effects `α`, `π` and `γ`, the deviation terms. The cross-hazard rate ratio of two strata `j` and
`k` with hazard rates `ℓj` and `ℓk` is `RR(a, p) = ℓj(a, p) / ℓk(a, p)`. A function `R` on the
diagram is

* PH-L (`IsPHL`, longitudinal) when it depends on `(a, p)` only through the cohort `p - a`;
* PH-T (`IsPHT`, time) when it depends on `(a, p)` only through the age `a`;
* PH-X (`IsPHX`, cross-sectional) when it depends on `(a, p)` only through the period `p`;
* PH-A (`IsPHA`, absolute) when it is constant on the diagram;
* N-PH when it is none of PH-L, PH-T and PH-X.

`ProportionalityClass` labels the five classes PH-L only, PH-T only, PH-X only, PH-A and N-PH, and
`ProportionalityClass.Holds` gives their members: PH-L only means PH-L but neither PH-T nor PH-X,
and likewise for PH-T only and PH-X only.

## Main result

* `proportionality_classes`: let `A, P ≥ 2` and let two strata have hazard rates that follow
  age-period-cohort models. If two of PH-L, PH-T and PH-X hold for their cross-hazard rate ratio,
  then PH-A holds, and so does the third. The ratio is in exactly one of the five classes, and it
  is PH-L only if and only if it is PH-L but not PH-A, and likewise for PH-T only and PH-X only.
  Under PH-A, the first stratum's hazard rate follows a model whose deviation terms are those of
  the second stratum's model, and whenever the two hazard rates follow models whose deviation
  terms coincide on the diagram, the ratio is `e^{μj - μk}` at every cell, where `μj` and `μk`
  are the intercepts of those models.

The first clause uses only the geometry of the diagram. If `R` depends only on the cohort and
only on the age, the cells `(a, 1)` and `(a + 1, 2)` lie on one cohort, so `R` takes the same
value at the ages `a` and `a + 1`; this needs `P ≥ 2`. If `R` depends only on the cohort and only
on the period, the cells `(1, p)` and `(2, p + 1)` give the same for the periods `p` and `p + 1`,
which needs `A ≥ 2`. If it depends only on the age and only on the period, `R(a, p) = R(a, 1)` and
`R(a, 1) = R(1, 1)`.

## References

* P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort analysis,
  BMC Medical Research Methodology 23 (2023) 238: Introduction; Methods, sections "Cross-hazard
  rate ratios: four canonical proportionalities" and "A fundamental theorem for comparative
  age-period-cohort analysis", with the latter's subsections "PH-L: Longitudinal in age", "PH-T:
  Cross-sectional in period", "PH-T: Cross-sectional in cohort", "PH-X: Cross-sectional in age",
  "PH-A: Absolute proportionality" and "N-PH: Not proportional"; Fig. 3 and Table 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CrossHazardProportionality

open Set

/-- **Age-period-cohort model of a hazard rate on a Lexis diagram.** The parameters of the model
`log λ(a, p) = μ + α(a) + π(p) + γ(p - a)` of a hazard rate `λ` in age group `a` and calendar
period `p`: an intercept `μ`, age effects `α a`, period effects `π p` and cohort effects `γ c`,
where the birth cohort `c = p - a` is an integer. The age, period and cohort effects are arbitrary
functions; they are the model's deviation terms from its intercept.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, which fits an extended version of Holford's
classic age-period-cohort model (Introduction) to the hazard rates of each stratum on a Lexis
diagram, the cohort of a cell being `c* = p* - a*` (Methods, section "A fundamental theorem for
comparative age-period-cohort analysis"). The model has an intercept `μ^(g)` (section "PH-A:
Absolute proportionality"), trend parameters and age, period and cohort deviations (Table 1, rows
B to E). The source decomposes the fitted rates into products of its estimable functions and
exponentials of the period or cohort deviations (section "PH-L: Longitudinal in age"; Table 1,
row A) and compares the estimable functions on the log scale (Table 1, rows G to J and
footnote c), but does not write the model out. Taking the age, period and cohort effects as
arbitrary functions that absorb the trend parameters is this formalization's encoding. -/
structure APCModel where
  /-- The intercept `μ`. -/
  μ : ℝ
  /-- The effect `α a` of age group `a`. -/
  α : ℕ → ℝ
  /-- The effect `π p` of calendar period `p`. -/
  π : ℕ → ℝ
  /-- The effect `γ c` of birth cohort `c = p - a`. -/
  γ : ℤ → ℝ

/-- **Hazard rate following an age-period-cohort model.** On the Lexis diagram with `A` age groups
and `P` calendar periods, a hazard rate `ℓ`, with `ℓ a p` the rate in age group `a` and period `p`,
follows the age-period-cohort model `m` when at every cell `(a, p)` with `1 ≤ a ≤ A` and
`1 ≤ p ≤ P` it is positive and `log ℓ(a, p) = m.μ + m.α a + m.π p + m.γ (p - a)`, the cohort
`p - a` being computed in `ℤ`. Values of `ℓ` off the diagram are unconstrained.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods: section "Cross-hazard rate ratios: four
canonical proportionalities", for sets of hazard rates over one Lexis diagram, each following an
age-period-cohort model, and Table 1, footnote a, for a diagram with `A` age groups and `P`
calendar periods. The explicit positivity hypothesis, which lets the equation for the logarithm
determine the rate, and the encoding cell by cell, which requires nothing off the diagram, are
original to this formalization. -/
def FollowsAPCModel (A P : ℕ) (ℓ : ℕ → ℕ → ℝ) (m : APCModel) : Prop :=
  ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P,
    0 < ℓ a p ∧ Real.log (ℓ a p) = m.μ + m.α a + m.π p + m.γ ((p : ℤ) - a)

/-- **Longitudinal (PH-L) proportionality on a Lexis diagram.** A function `R` on the Lexis
diagram with `A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-L when it depends on the cell `(a, p)` only
through the birth cohort `p - a` (it is constant along the diagonals of the diagram): there is a
function `φ : ℤ → ℝ` with `R a p = φ (p - a)` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, panel A, for cross-hazard rate ratios constant along the
diagonals, that is, across the cells of each birth cohort. Stating it for any function on the
diagram is original to this formalization. -/
def IsPHL (A P : ℕ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∃ φ : ℤ → ℝ, ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, R a p = φ ((p : ℤ) - a)

/-- **Time (PH-T) proportionality on a Lexis diagram.** A function `R` on the Lexis diagram with
`A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-T when it depends on the cell `(a, p)` only
through the age group `a` (it is constant across the periods): there is a function `ψ : ℕ → ℝ`
with `R a p = ψ a` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, panel B, for cross-hazard rate ratios constant across the
rows, that is, across the periods. Stating it for any function on the diagram is original to this
formalization. -/
def IsPHT (A P : ℕ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∃ ψ : ℕ → ℝ, ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, R a p = ψ a

/-- **Cross-sectional (PH-X) proportionality on a Lexis diagram.** A function `R` on the Lexis
diagram with `A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-X when it depends on the cell `(a, p)` only
through the period `p` (it is constant across the age groups): there is a function `χ : ℕ → ℝ`
with `R a p = χ p` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, panel C, for cross-hazard rate ratios constant down the
columns, that is, across the age groups. Stating it for any function on the diagram is original
to this formalization. -/
def IsPHX (A P : ℕ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∃ χ : ℕ → ℝ, ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, R a p = χ p

/-- **Absolute (PH-A) proportionality on a Lexis diagram.** A function `R` on the Lexis diagram
with `A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-A when it is constant on the diagram: there
is a real `r` with `R a p = r` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, panel D, for cross-hazard rate ratios constant
everywhere. Stating it for any function on the diagram is original to this formalization. -/
def IsPHA (A P : ℕ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∃ r : ℝ, ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, R a p = r

/-- **Proportionality classes of comparative age-period-cohort analysis.** The labels of the five
classes of a cross-hazard rate ratio on a Lexis diagram: PH-L only (`phlOnly`), PH-T only
(`phtOnly`), PH-X only (`phxOnly`), PH-A (`pha`) and N-PH (`nph`). Their members are given by
`ProportionalityClass.Holds`.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, for the five possibilities PH-L, PH-T, PH-X, PH-A and
N-PH. The names PH-L only, PH-T only and PH-X only are original to this formalization. -/
inductive ProportionalityClass
  /-- PH-L only. -/
  | phlOnly
  /-- PH-T only. -/
  | phtOnly
  /-- PH-X only. -/
  | phxOnly
  /-- PH-A. -/
  | pha
  /-- N-PH. -/
  | nph
  deriving DecidableEq

/-- **Membership in a proportionality class of comparative age-period-cohort analysis.** For a
function `R` on the Lexis diagram with `A` age groups and `P` calendar periods, such as a
cross-hazard rate ratio: `R` is PH-L only when it is PH-L (`IsPHL`) but neither PH-T (`IsPHT`) nor
PH-X (`IsPHX`), PH-T only when it is PH-T but neither PH-L nor PH-X, PH-X only when it is PH-X but
neither PH-L nor PH-T, PH-A when it is PH-A (`IsPHA`), and N-PH when it is none of PH-L, PH-T and
PH-X.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods: section "Cross-hazard rate ratios: four
canonical proportionalities" and Fig. 3, for the five classes, with PH-A constant everywhere
(panel D); section "PH-A: Absolute proportionality", for PH-A as the case where all three hold;
the subsections "PH-L: Longitudinal in age", "PH-T: Cross-sectional in period", "PH-T:
Cross-sectional in cohort" and "PH-X: Cross-sectional in age", whose definitions of PH-L, PH-T and
PH-X require rate ratio curves of the strata that are "not equal for any two or more stratum",
which leaves PH-A out of each; and section "N-PH: Not proportional", for N-PH as the case where
none of PH-L, PH-T and PH-X holds. Reading PH-L only, PH-T only and PH-X only as the cases where
exactly one of PH-L, PH-T and PH-X holds, and stating the classes for any function on the
diagram, are original to this formalization. -/
def ProportionalityClass.Holds (c : ProportionalityClass) (A P : ℕ) (R : ℕ → ℕ → ℝ) : Prop :=
  match c with
  | .phlOnly => IsPHL A P R ∧ ¬IsPHT A P R ∧ ¬IsPHX A P R
  | .phtOnly => IsPHT A P R ∧ ¬IsPHL A P R ∧ ¬IsPHX A P R
  | .phxOnly => IsPHX A P R ∧ ¬IsPHL A P R ∧ ¬IsPHT A P R
  | .pha => IsPHA A P R
  | .nph => ¬IsPHL A P R ∧ ¬IsPHT A P R ∧ ¬IsPHX A P R

section Classes

variable {A P : ℕ} {R : ℕ → ℕ → ℝ}

-- A function that takes the same value at `a` and `a + 1` whenever `1 ≤ a` and `a + 1 ≤ n` is
-- constant on `1, …, n`.
private theorem eq_at_one_of_succ {n : ℕ} {f : ℕ → ℝ}
    (h : ∀ a, 1 ≤ a → a + 1 ≤ n → f (a + 1) = f a) : ∀ a ∈ Icc 1 n, f a = f 1 := by
  rintro a ⟨h1, h2⟩
  induction a, h1 using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [h b hb h2, ih (by omega)]

private theorem isPHL_of_isPHA (h : IsPHA A P R) : IsPHL A P R := by
  obtain ⟨r, hr⟩ := h
  exact ⟨fun _ => r, hr⟩

private theorem isPHT_of_isPHA (h : IsPHA A P R) : IsPHT A P R := by
  obtain ⟨r, hr⟩ := h
  exact ⟨fun _ => r, hr⟩

private theorem isPHX_of_isPHA (h : IsPHA A P R) : IsPHX A P R := by
  obtain ⟨r, hr⟩ := h
  exact ⟨fun _ => r, hr⟩

-- PH-L and PH-T give PH-A when `P ≥ 2`: the cells `(a, 1)` and `(a + 1, 2)` share a cohort.
private theorem isPHA_of_isPHL_of_isPHT (hP : 2 ≤ P) (hL : IsPHL A P R) (hT : IsPHT A P R) :
    IsPHA A P R := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨ψ, hψ⟩ := hT
  have step : ∀ a, 1 ≤ a → a + 1 ≤ A → ψ (a + 1) = ψ a := by
    intro a h1 h2
    have hu : a + 1 ∈ Icc 1 A := ⟨by omega, h2⟩
    have hv : a ∈ Icc 1 A := ⟨h1, by omega⟩
    have h1P : 1 ∈ Icc 1 P := ⟨le_rfl, by omega⟩
    have h2P : 2 ∈ Icc 1 P := ⟨by omega, hP⟩
    rw [← hψ _ hu _ h2P, ← hψ _ hv _ h1P, hφ _ hu _ h2P, hφ _ hv _ h1P]
    congr 1
    omega
  exact ⟨ψ 1, fun a ha p hp => (hψ a ha p hp).trans (eq_at_one_of_succ step a ha)⟩

-- PH-L and PH-X give PH-A when `A ≥ 2`: the cells `(1, p)` and `(2, p + 1)` share a cohort.
private theorem isPHA_of_isPHL_of_isPHX (hA : 2 ≤ A) (hL : IsPHL A P R) (hX : IsPHX A P R) :
    IsPHA A P R := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨χ, hχ⟩ := hX
  have step : ∀ p, 1 ≤ p → p + 1 ≤ P → χ (p + 1) = χ p := by
    intro p h1 h2
    have hu : p + 1 ∈ Icc 1 P := ⟨by omega, h2⟩
    have hv : p ∈ Icc 1 P := ⟨h1, by omega⟩
    have h1A : 1 ∈ Icc 1 A := ⟨le_rfl, by omega⟩
    have h2A : 2 ∈ Icc 1 A := ⟨by omega, hA⟩
    rw [← hχ _ h2A _ hu, ← hχ _ h1A _ hv, hφ _ h2A _ hu, hφ _ h1A _ hv]
    congr 1
    omega
  exact ⟨χ 1, fun a ha p hp => (hχ a ha p hp).trans (eq_at_one_of_succ step p hp)⟩

-- PH-T and PH-X give PH-A: `R(a, p) = R(a, 1) = R(1, 1)`.
private theorem isPHA_of_isPHT_of_isPHX (hP : 1 ≤ P) (hT : IsPHT A P R) (hX : IsPHX A P R) :
    IsPHA A P R := by
  obtain ⟨ψ, hψ⟩ := hT
  obtain ⟨χ, hχ⟩ := hX
  have h1P : 1 ∈ Icc 1 P := ⟨le_rfl, hP⟩
  exact ⟨χ 1, fun a ha p hp => by rw [hψ a ha p hp, ← hψ a ha 1 h1P, hχ a ha 1 h1P]⟩

private theorem holds_unique {c c' : ProportionalityClass} (h : c.Holds A P R)
    (h' : c'.Holds A P R) : c = c' := by
  have hL : IsPHA A P R → IsPHL A P R := isPHL_of_isPHA
  have hT : IsPHA A P R → IsPHT A P R := isPHT_of_isPHA
  have hX : IsPHA A P R → IsPHX A P R := isPHX_of_isPHA
  cases c <;> cases c' <;> simp only [ProportionalityClass.Holds] at h h' <;> first | rfl | tauto

private theorem holds_exists (hA : 2 ≤ A) (hP : 2 ≤ P) :
    ∃ c : ProportionalityClass, c.Holds A P R := by
  by_cases hL : IsPHL A P R <;> by_cases hT : IsPHT A P R <;> by_cases hX : IsPHX A P R
  · exact ⟨.pha, isPHA_of_isPHL_of_isPHT hP hL hT⟩
  · exact ⟨.pha, isPHA_of_isPHL_of_isPHT hP hL hT⟩
  · exact ⟨.pha, isPHA_of_isPHL_of_isPHX hA hL hX⟩
  · exact ⟨.phlOnly, hL, hT, hX⟩
  · exact ⟨.pha, isPHA_of_isPHT_of_isPHX (by omega) hT hX⟩
  · exact ⟨.phtOnly, hT, hL, hX⟩
  · exact ⟨.phxOnly, hX, hL, hT⟩
  · exact ⟨.nph, hL, hT, hX⟩

end Classes

/-- **Cross-hazard proportionality classes in age-period-cohort models.** Let `A ≥ 2` and
`P ≥ 2`, and let two strata `j` and `k` have hazard rates `ℓj` and `ℓk` on the Lexis diagram with
age groups `1 ≤ a ≤ A` and calendar periods `1 ≤ p ≤ P` that follow age-period-cohort models `mj`
and `mk` (`FollowsAPCModel`: at every cell `(a, p)` the rate is positive and its logarithm is
`μ + α(a) + π(p) + γ(p - a)`, with the intercept `μ` and the deviation terms `α`, `π` and `γ` of
the model). Let `RR(a, p) = ℓj(a, p) / ℓk(a, p)` be their cross-hazard rate ratio. Then:

* if two of PH-L, PH-T and PH-X (`IsPHL`, `IsPHT`, `IsPHX`) hold for `RR`, then PH-A (`IsPHA`)
  holds for `RR`, and so does the third;
* `RR` is in exactly one of the five classes PH-L only, PH-T only, PH-X only, PH-A and N-PH
  (`ProportionalityClass.Holds`), and it is PH-L only if and only if it is PH-L but not PH-A,
  PH-T only if and only if it is PH-T but not PH-A, and PH-X only if and only if it is PH-X but
  not PH-A;
* if `RR` is PH-A, then `ℓj` follows an age-period-cohort model `m` whose deviation terms are
  those of `mk`, `m.α = mk.α`, `m.π = mk.π` and `m.γ = mk.γ`, and `RR(a, p) = e^{m.μ - mk.μ}` at
  every cell; and whenever `ℓj` and `ℓk` follow models `nj` and `nk` whose deviation terms
  coincide on the diagram (`nj.α a = nk.α a` for `1 ≤ a ≤ A`, `nj.π p = nk.π p` for `1 ≤ p ≤ P`
  and `nj.γ c = nk.γ c` for every cohort `1 - A ≤ c ≤ P - 1`), `RR(a, p) = e^{nj.μ - nk.μ}` at
  every cell.

Source: P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort
analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods: section "Cross-hazard rate ratios: four
canonical proportionalities" with Fig. 3, for the five possibilities and for any two of PH-L, PH-T
and PH-X implying the third, so that there are five classes rather than eight; the subsections
"PH-L: Longitudinal in age", "PH-T: Cross-sectional in period", "PH-T: Cross-sectional in cohort"
and "PH-X: Cross-sectional in age", whose definitions of PH-L, PH-T and PH-X require rate ratio
curves of the strata that are "not equal for any two or more stratum", which leaves PH-A out of
each; section "PH-A: Absolute proportionality", for the same implication and for
`RR = e^{μ(j) - μ(k)}` under PH-A; section "N-PH: Not proportional"; and Table 1, column PH-A,
where the trend parameters and the age, period and cohort deviations of the strata are equal. The
hypotheses `A, P ≥ 2`, the statement in terms of a model of `ℓj` with the deviation terms of `mk`,
and the proofs, among them those that `RR` is in exactly one of the five classes and that PH-L
only, PH-T only and PH-X only are PH-L, PH-T and PH-X without PH-A, are original to this
formalization. -/
theorem proportionality_classes {A P : ℕ} (hA : 2 ≤ A) (hP : 2 ≤ P) {ℓj ℓk : ℕ → ℕ → ℝ}
    {mj mk : APCModel} (hj : FollowsAPCModel A P ℓj mj) (hk : FollowsAPCModel A P ℓk mk) :
    let RR : ℕ → ℕ → ℝ := fun a p => ℓj a p / ℓk a p
    ((IsPHL A P RR → IsPHT A P RR → IsPHA A P RR ∧ IsPHX A P RR) ∧
      (IsPHL A P RR → IsPHX A P RR → IsPHA A P RR ∧ IsPHT A P RR) ∧
      (IsPHT A P RR → IsPHX A P RR → IsPHA A P RR ∧ IsPHL A P RR)) ∧
    (∃! c : ProportionalityClass, c.Holds A P RR) ∧
    ((ProportionalityClass.phlOnly.Holds A P RR ↔ IsPHL A P RR ∧ ¬IsPHA A P RR) ∧
      (ProportionalityClass.phtOnly.Holds A P RR ↔ IsPHT A P RR ∧ ¬IsPHA A P RR) ∧
      (ProportionalityClass.phxOnly.Holds A P RR ↔ IsPHX A P RR ∧ ¬IsPHA A P RR)) ∧
    (IsPHA A P RR →
      (∃ m : APCModel, FollowsAPCModel A P ℓj m ∧ m.α = mk.α ∧ m.π = mk.π ∧ m.γ = mk.γ ∧
        ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, RR a p = Real.exp (m.μ - mk.μ)) ∧
      ∀ nj nk : APCModel, FollowsAPCModel A P ℓj nj → FollowsAPCModel A P ℓk nk →
        (∀ a ∈ Icc 1 A, nj.α a = nk.α a) → (∀ p ∈ Icc 1 P, nj.π p = nk.π p) →
        (∀ c ∈ Icc (1 - (A : ℤ)) ((P : ℤ) - 1), nj.γ c = nk.γ c) →
        ∀ a ∈ Icc 1 A, ∀ p ∈ Icc 1 P, RR a p = Real.exp (nj.μ - nk.μ)) := by
  intro RR
  have hLT : IsPHL A P RR → IsPHT A P RR → IsPHA A P RR := isPHA_of_isPHL_of_isPHT hP
  have hLX : IsPHL A P RR → IsPHX A P RR → IsPHA A P RR := isPHA_of_isPHL_of_isPHX hA
  have hTX : IsPHT A P RR → IsPHX A P RR → IsPHA A P RR :=
    isPHA_of_isPHT_of_isPHX (by omega)
  refine ⟨⟨fun hL hT => ?_, fun hL hX => ?_, fun hT hX => ?_⟩, ?_, ⟨?_, ?_, ?_⟩,
    fun hAbs => ⟨?_, ?_⟩⟩
  · exact ⟨hLT hL hT, isPHX_of_isPHA (hLT hL hT)⟩
  · exact ⟨hLX hL hX, isPHT_of_isPHA (hLX hL hX)⟩
  · exact ⟨hTX hT hX, isPHL_of_isPHA (hTX hT hX)⟩
  · obtain ⟨c, hc⟩ := holds_exists (R := RR) hA hP
    exact ⟨c, hc, fun c' hc' => holds_unique hc' hc⟩
  · exact ⟨fun ⟨hL, hT, _⟩ => ⟨hL, fun h => hT (isPHT_of_isPHA h)⟩,
      fun ⟨hL, hN⟩ => ⟨hL, fun hT => hN (hLT hL hT), fun hX => hN (hLX hL hX)⟩⟩
  · exact ⟨fun ⟨hT, hL, _⟩ => ⟨hT, fun h => hL (isPHL_of_isPHA h)⟩,
      fun ⟨hT, hN⟩ => ⟨hT, fun hL => hN (hLT hL hT), fun hX => hN (hTX hT hX)⟩⟩
  · exact ⟨fun ⟨hX, hL, _⟩ => ⟨hX, fun h => hL (isPHL_of_isPHA h)⟩,
      fun ⟨hX, hN⟩ => ⟨hX, fun hL => hN (hLX hL hX), fun hT => hN (hTX hT hX)⟩⟩
  · obtain ⟨r, hr⟩ := hAbs
    refine ⟨⟨mk.μ + Real.log r, mk.α, mk.π, mk.γ⟩, fun a ha p hp => ?_, rfl, rfl, rfl,
      fun a ha p hp => ?_⟩
    · obtain ⟨hjpos, -⟩ := hj a ha p hp
      obtain ⟨hkpos, hklog⟩ := hk a ha p hp
      have e : ℓj a p / ℓk a p = r := hr a ha p hp
      have hrpos : 0 < r := e ▸ div_pos hjpos hkpos
      refine ⟨hjpos, ?_⟩
      rw [(div_eq_iff hkpos.ne').1 e, Real.log_mul hrpos.ne' hkpos.ne', hklog]
      ring
    · obtain ⟨hjpos, -⟩ := hj a ha p hp
      obtain ⟨hkpos, -⟩ := hk a ha p hp
      have e : ℓj a p / ℓk a p = r := hr a ha p hp
      have hrpos : 0 < r := e ▸ div_pos hjpos hkpos
      change ℓj a p / ℓk a p = Real.exp (mk.μ + Real.log r - mk.μ)
      rw [e, add_sub_cancel_left, Real.exp_log hrpos]
  · intro nj nk hnj hnk hα hπ hγ a ha p hp
    obtain ⟨hjpos, hjlog⟩ := hnj a ha p hp
    obtain ⟨hkpos, hklog⟩ := hnk a ha p hp
    have hc : (p : ℤ) - a ∈ Icc (1 - (A : ℤ)) ((P : ℤ) - 1) := by
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hp1, hp2⟩ := hp
      constructor <;> omega
    have ej : ℓj a p = Real.exp (nj.μ + nj.α a + nj.π p + nj.γ ((p : ℤ) - a)) := by
      rw [← hjlog, Real.exp_log hjpos]
    have ek : ℓk a p = Real.exp (nk.μ + nk.α a + nk.π p + nk.γ ((p : ℤ) - a)) := by
      rw [← hklog, Real.exp_log hkpos]
    change ℓj a p / ℓk a p = Real.exp (nj.μ - nk.μ)
    rw [ej, ek, ← Real.exp_sub, hα a ha, hπ p hp, hγ _ hc]
    congr 1
    ring

end Domains.Biology.Epidemiology.CrossHazardProportionality
