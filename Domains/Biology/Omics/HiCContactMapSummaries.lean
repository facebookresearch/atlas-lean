/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogLogSlope
public import MathlibExt.LinearAlgebra.Matrix.OffsetDiagonalMean

/-!
# Hi-C contact-map summaries

A contact matrix `A` over the genomic bins `0, …, n - 1` of a region has a set `V` of valid
(unfiltered) bins. Its expected contact frequency, or contact-probability scaling, at a
separation of `s` bins is the mean over valid pairs at that separation,

$$P(s) = \frac{1}{\#\{(i, j) : i, j \in V,\ j - i = s\}} \sum_{i, j \in V,\ j - i = s} A_{ij},$$

its local slope on log–log axes is `d log P / d log s` of the curve smoothed in log space, and
the observed-over-expected map is `Ã i j = A i j / P(|i - j|)`. A cis compartment profile is an
eigenvector of `Ã`, oriented by its correlation with a phasing track `g` (for example the GC
content of each bin); among a family of eigenvectors, the selected one is the one most correlated
with `g`. For an assignment `c` of bins to classes, the saddle summary at classes `p, q` is the
mean of `Ã i j` over bins `i` in class `p` and `j` in class `q`.

## Conventions

* Bins are `Fin n`, separations are natural numbers, and `|i - j|` is `((j : ℤ) - i).natAbs`.
* The contact matrix is any real matrix; theorems that need symmetry assume `A.IsSymm`.
* Means are sums divided by counts and are `0` when nothing is averaged; in particular
  `P(s) = 0` at a separation with no valid pair, and an entry of `Ã` is `0` where `P` is `0`.
* The expected curve is smoothed in log space with a kernel `K : ℝ → ℝ` over the separations
  `1 ≤ s < n` that have a valid pair (`observedSeparations V`), with weights `K (log s - log t)`.
* The phasing correlation is the sample (Pearson) correlation over the valid bins.
* Classes are values of an arbitrary map `c : Fin n → κ`; the saddle averages over all pairs of
  bins in the two classes, so bins left out of the summary are given a class of their own (for
  example `none` in `Option`).

## Main definitions

* `expected A V s`: the expected contact frequency `P(s)`.
* `observedSeparations V`: the separations `1 ≤ s < n` with at least one valid pair.
* `smoothedExpected K A V`: the expected curve smoothed in log space with kernel `K`.
* `localSlope K A V s`: the log–log slope of the smoothed expected curve at `s`.
* `observedOverExpected A V`: the observed-over-expected map `Ã`.
* `IsCisCompartmentProfile A V g x`: `x` is a phased eigenvector of `Ã`.
* `IsPhasingOrder V g u`: the family `u` is sorted by decreasing absolute correlation with `g`.
* `IsPhasedCompartmentProfile A V g u x`: `x` is the phased member of the eigenvector family `u`
  most correlated with `g`.
* `saddle A V c p q`: the saddle summary.

## Main results

* `expected_eq_powerLaw`: if `A i j = c * (j - i) ^ α` whenever `i ≤ j`, then `P(s) = c * s ^ α`
  at every separation `s` with a valid pair.
* `observedOverExpected_eq_one_of_distanceDecay`: if `A i j = t |j - i|` for all bins, then
  `Ã i j = 1` at valid bins `i, j` with `t |j - i| ≠ 0`.
* `expected_observedOverExpected`: the observed-over-expected map has expected curve `1` at every
  separation where `P(s) ≠ 0`.
* `localSlope_smul`: for a positive kernel, a nonempty set of observed separations, `P(t) > 0`
  at every observed separation `t` and `a ≠ 0`, the contact matrices `a • A` and `A` have the
  same local slope.
* `saddle_smul`, `saddle_comm_of_isSymm`: for `a ≠ 0` the saddles of `a • A` and `A` are equal,
  and the saddle of a symmetric contact matrix is symmetric in the two classes.
* `IsCisCompartmentProfile.eigen_and_correlation_nonneg`: a profile is a nonzero eigenvector of
  `Ã` with nonnegative correlation with the phasing track.
* `isPhasedCompartmentProfile_of_isPhasingOrder`: if every member of a nonempty family is a
  nonzero eigenvector of `Ã` and the family is in phasing order, the phased first member is the
  selected profile.
* `saddle_eq_of_classConstant`: if `Ã i j = M (c i) (c j)` for all bins and the classes `p` and
  `q` are nonempty, the saddle at `p, q` is `M p q`.

## References

* Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna,
  A. Goloborodko, M. Imakaev, B. A. Oksuz, S. V. Venev and Y. Xiao, "Cooltools: enabling
  high-resolution Hi-C analysis in Python", PLoS Computational Biology 20 (2024) e1012067,
  Results, "Contacts-vs-distance & expected" (paragraphs 1–2, Fig 2), "Compartmentalization"
  (paragraph 2, Fig 3) and "Pairwise class-averaging & saddles" (paragraph 2, Fig 4),
  <https://doi.org/10.1371/journal.pcbi.1012067>.
-/

@[expose] public section

namespace Domains.Biology.Omics.HiCContactMapSummaries

open MetaMathlibExt Matrix

variable {n : ℕ}

/-- **Expected contact frequency (contact-probability scaling).** For a contact matrix
`A : Matrix (Fin n) (Fin n) ℝ` over the genomic bins of a region, the set `V` of valid bins and a
separation `s` in bins, `expected A V s = offsetMean A V s` is `P(s)`, the mean of `A i j` over
the valid pairs `i, j ∈ V` with `j - i = s`. Lean convention: it is `0` when no valid pair has
separation `s`.

Source: Open2C (N. Abdennur et al.), "Cooltools: enabling high-resolution Hi-C analysis in
Python", PLoS Comput. Biol. 20 (2024) e1012067, Results, "Contacts-vs-distance & expected",
paragraphs 1–2 and Fig 2c (average contact frequency versus genomic separation, with filtered-out
bins accounted for). -/
noncomputable def expected (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (s : ℕ) : ℝ :=
  offsetMean A V s

/-- **Observed separations.** For a set `V` of valid bins, `observedSeparations V` is the finite
set of separations `s` with `0 < s < n` for which some pair of valid bins `i, j ∈ V` has
`j - i = s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (the number of valid bin pairs per distance). -/
def observedSeparations (V : Finset (Fin n)) : Finset ℕ :=
  (Finset.range n).filter fun s => 0 < s ∧ (offsetPairs V s).Nonempty

/-- **Expected curve smoothed in log space.** For a kernel `K : ℝ → ℝ`, a contact matrix `A`
and valid bins `V`, `smoothedExpected K A V s` is the kernel average of the values
`expected A V t` over the observed separations `t`, with weights `K (log s - log t)`, as
`logKernelSmooth K (observedSeparations V) x (expected A V) s` with positions `x t = t`. Lean
convention: it is `0` when the total weight at `s` is `0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (`P(s)` curves smoothed in log space). -/
noncomputable def smoothedExpected (K : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Finset (Fin n)) (s : ℝ) : ℝ :=
  logKernelSmooth K (observedSeparations V) (fun t : ℕ => (t : ℝ)) (expected A V) s

/-- **Local slope of the contact-probability curve.** For a kernel `K`, a contact matrix `A` and
valid bins `V`, `localSlope K A V s = logLogSlope (smoothedExpected K A V) s`, the derivative
`d log P / d log s` at `s` of the expected curve smoothed in log space.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraphs 1–2 (the derivative of `P(s)`, computed from the
curve smoothed in log space). -/
noncomputable def localSlope (K : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n))
    (s : ℝ) : ℝ :=
  logLogSlope (smoothedExpected K A V) s

/-- **Observed-over-expected map.** For a contact matrix `A` and valid bins `V`,
`observedOverExpected A V i j = A i j / P(|i - j|)`, with `P = expected A V` and
`|i - j| = ((j : ℤ) - i).natAbs`; this is `divOffsetMean A V`. Lean convention: an entry is `0`
where `P(|i - j|) = 0`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3a (observed maps divided by expected). -/
noncomputable def observedOverExpected (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  divOffsetMean A V

/-- **Cis compartment profile.** For a contact matrix `A`, valid bins `V` and a phasing track
`g : Fin n → ℝ`, `IsCisCompartmentProfile A V g x` holds when there are a nonzero vector `v` and
a real `μ` with `observedOverExpected A V *ᵥ v = μ • v` and `x = phaseBy V g v`: `x` is the
eigenvector `v` of the observed-over-expected map when `0 ≤ centeredInner V v g`, and `-v`
otherwise.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3 (eigenvectors of the observed-over-expected map,
oriented by a phasing track). -/
def IsCisCompartmentProfile (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n))
    (g x : Fin n → ℝ) : Prop :=
  ∃ v : Fin n → ℝ, ∃ μ : ℝ, v ≠ 0 ∧ observedOverExpected A V *ᵥ v = μ • v ∧ x = phaseBy V g v

/-- **Order of eigenvectors by correlation with a phasing track.** For valid bins `V`, a phasing
track `g` and a family `u : Fin m → Fin n → ℝ`, `IsPhasingOrder V g u` holds when
`k ↦ |setCorrelation V (u k) g|` is antitone: the members are listed by nonincreasing
absolute sample correlation with `g` over the valid bins.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 (eigenvectors sorted according to their correlation with a
phasing track). -/
def IsPhasingOrder {m : ℕ} (V : Finset (Fin n)) (g : Fin n → ℝ) (u : Fin m → Fin n → ℝ) :
    Prop :=
  Antitone fun k => |setCorrelation V (u k) g|

/-- **Phasing-selected compartment profile.** For a contact matrix `A`, valid bins `V`, a phasing
track `g` and a family `u : Fin m → Fin n → ℝ`, `IsPhasedCompartmentProfile A V g u x` holds when
every `u k` is a nonzero eigenvector of `observedOverExpected A V`, and for some index `k` the
absolute correlation `|setCorrelation V (u k) g|` is the largest in the family and
`x = phaseBy V g (u k)`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", Fig 3c (the final cis compartment profile is the eigenvector most
correlated with a phasing track, oriented to have a positive correlation). -/
def IsPhasedCompartmentProfile {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n))
    (g : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ k, u k ≠ 0 ∧ ∃ μ : ℝ, observedOverExpected A V *ᵥ u k = μ • u k) ∧
    ∃ k, (∀ l, |setCorrelation V (u l) g| ≤ |setCorrelation V (u k) g|) ∧ x = phaseBy V g (u k)

/-- **Saddle summary.** For a contact matrix `A`, valid bins `V`, an assignment `c : Fin n → κ`
of bins to classes and classes `p, q`,
`saddle A V c p q = classBlockMean (observedOverExpected A V) Finset.univ c p q`, the mean of
`observedOverExpected A V i j` over the bins `i` with `c i = p` and `j` with `c j = q`. Lean
convention: it is `0` when a class is empty.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 and Fig 4 (averages of observed-over-expected
pixels over each pair of classes). -/
noncomputable def saddle {κ : Type*} [DecidableEq κ] (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Finset (Fin n)) (c : Fin n → κ) (p q : κ) : ℝ :=
  classBlockMean (observedOverExpected A V) Finset.univ c p q

/-- **Expected curve of a power-law contact matrix.** Let `A i j = c * (j - i) ^ α` whenever
`i ≤ j`, with the separation cast to `ℝ`. If some valid pair has separation `s`, then
`expected A V s = c * s ^ α`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (the scaling of contact probability with genomic
separation). -/
theorem expected_eq_powerLaw {A : Matrix (Fin n) (Fin n) ℝ} {V : Finset (Fin n)} {s : ℕ}
    {c α : ℝ} (hA : ∀ i j : Fin n, (i : ℕ) ≤ j → A i j = c * (((j : ℕ) - i : ℕ) : ℝ) ^ α)
    (hs : (offsetPairs V s).Nonempty) : expected A V s = c * (s : ℝ) ^ α :=
  offsetMean_eq_of_upper (fun k => c * (k : ℝ) ^ α) hA hs

/-- **Observed-over-expected map of a distance-dependent contact matrix.** Let
`A i j = t |j - i|` for all bins, with `|j - i| = ((j : ℤ) - i).natAbs`. If `i ∈ V`, `j ∈ V`
and `t |j - i| ≠ 0`, then `observedOverExpected A V i j = 1`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (locus-specific features measured relative to the
distance-dependent trend). -/
theorem observedOverExpected_eq_one_of_distanceDecay {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Finset (Fin n)} (t : ℕ → ℝ) (hA : ∀ i j, A i j = t ((j : ℤ) - i).natAbs) {i j : Fin n}
    (hi : i ∈ V) (hj : j ∈ V) (ht : t ((j : ℤ) - i).natAbs ≠ 0) :
    observedOverExpected A V i j = 1 :=
  divOffsetMean_eq_one_of_distance t hA hi hj ht

/-- **The observed-over-expected map has expected curve one.** If `expected A V s ≠ 0`, then
`expected (observedOverExpected A V) V s = 1`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 1 (locus-specific features increase or decrease
contact frequency relative to the expected trend). -/
theorem expected_observedOverExpected {A : Matrix (Fin n) (Fin n) ℝ} {V : Finset (Fin n)}
    {s : ℕ} (h : expected A V s ≠ 0) : expected (observedOverExpected A V) V s = 1 :=
  offsetMean_divOffsetMean h

/-- **The local slope ignores a constant factor.** Let `K u > 0` for every `u`, let some
separation be observed, let `expected A V t > 0` at every observed separation `t`, and let
`a ≠ 0`. Then `localSlope K (a • A) V s = localSlope K A V s`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Contacts-vs-distance & expected", paragraph 2 (the derivative of the smoothed `P(s)`, from raw
data or with a correction weight). -/
theorem localSlope_smul {K : ℝ → ℝ} (hK : ∀ u, 0 < K u) {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Finset (Fin n)} (hV : (observedSeparations V).Nonempty)
    (hA : ∀ t ∈ observedSeparations V, 0 < expected A V t) {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    localSlope K (a • A) V s = localSlope K A V s := by
  have h : expected (a • A) V = fun t => a * expected A V t := funext (offsetMean_smul a A V)
  have h2 : smoothedExpected K (a • A) V =
      logKernelSmooth K (observedSeparations V) (fun t : ℕ => (t : ℝ))
        (fun t => a * expected A V t) := by
    funext t
    rw [smoothedExpected, h]
  rw [localSlope, localSlope, h2]
  exact logLogSlope_logKernelSmooth_const_mul hK hV hA ha s

/-- **A compartment profile is an eigenvector correlated with the phasing track.** If
`IsCisCompartmentProfile A V g x`, then `x ≠ 0`, `observedOverExpected A V *ᵥ x = μ • x` for some
real `μ`, and `0 ≤ setCorrelation V x g`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3 (eigenvectors of the observed-over-expected map,
oriented to have a positive correlation with a phasing track). -/
theorem IsCisCompartmentProfile.eigen_and_correlation_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Finset (Fin n)} {g x : Fin n → ℝ} (h : IsCisCompartmentProfile A V g x) :
    x ≠ 0 ∧ (∃ μ : ℝ, observedOverExpected A V *ᵥ x = μ • x) ∧ 0 ≤ setCorrelation V x g := by
  obtain ⟨v, μ, hv, he, rfl⟩ := h
  exact ⟨phaseBy_ne_zero V v g hv, ⟨μ, mulVec_phaseBy V v g he⟩,
    setCorrelation_phaseBy_nonneg V v g⟩

/-- **In a family sorted by correlation, the first member is selected.** Let every `u k` be a
nonzero eigenvector of `observedOverExpected A V`, let `IsPhasingOrder V g u` hold, and let
`0 < m`. Then `IsPhasedCompartmentProfile A V g u (phaseBy V g (u ⟨0, h0⟩))`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Compartmentalization", paragraph 2 and Fig 3c (sorting and orienting eigenvectors by a phasing
track). -/
theorem isPhasedCompartmentProfile_of_isPhasingOrder {m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Finset (Fin n)} {g : Fin n → ℝ} {u : Fin m → Fin n → ℝ}
    (hu : ∀ k, u k ≠ 0 ∧ ∃ μ : ℝ, observedOverExpected A V *ᵥ u k = μ • u k)
    (ho : IsPhasingOrder V g u) (h0 : 0 < m) :
    IsPhasedCompartmentProfile A V g u (phaseBy V g (u ⟨0, h0⟩)) :=
  ⟨hu, ⟨0, h0⟩, fun l => ho (show (⟨0, h0⟩ : Fin m) ≤ l from Nat.zero_le l.val), rfl⟩

/-- **Saddles of a symmetric contact matrix are symmetric.** If `A` is symmetric, then
`saddle A V c p q = saddle A V c q p`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 and Fig 4d (saddle plots). -/
theorem saddle_comm_of_isSymm {κ : Type*} [DecidableEq κ] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (V : Finset (Fin n)) (c : Fin n → κ) (p q : κ) :
    saddle A V c p q = saddle A V c q p :=
  classBlockMean_comm_of_isSymm (divOffsetMean_isSymm hA V) _ c p q

/-- **Saddles ignore a constant factor.** If `a ≠ 0`, then
`saddle (a • A) V c p q = saddle A V c p q`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 2 (observed-over-expected frequencies based on
raw counts or balanced data). -/
theorem saddle_smul {κ : Type*} [DecidableEq κ] {a : ℝ} (ha : a ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : Fin n → κ) (p q : κ) :
    saddle (a • A) V c p q = saddle A V c p q := by
  rw [saddle, observedOverExpected, divOffsetMean_smul ha, saddle, observedOverExpected]

/-- **Saddle of a class-constant observed-over-expected map.** Let `M : κ → κ → ℝ` satisfy
`observedOverExpected A V i j = M (c i) (c j)` for all bins. If some bin is in class `p` and
some bin is in class `q`, then `saddle A V c p q = M p q`.

Source: Open2C (N. Abdennur et al.), PLoS Comput. Biol. 20 (2024) e1012067, Results,
"Pairwise class-averaging & saddles", paragraph 1 (contact preferences between classes of
regions). -/
theorem saddle_eq_of_classConstant {κ : Type*} [DecidableEq κ] {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Finset (Fin n)} {c : Fin n → κ} {p q : κ} (M : κ → κ → ℝ)
    (h : ∀ i j, observedOverExpected A V i j = M (c i) (c j)) (hp : ∃ i, c i = p)
    (hq : ∃ j, c j = q) : saddle A V c p q = M p q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  refine classBlockMean_eq_of_eq M (fun i _ j _ => h i j) ⟨(i, j), ?_⟩
  simp [classBlockPairs, hi, hj]

end Domains.Biology.Omics.HiCContactMapSummaries
