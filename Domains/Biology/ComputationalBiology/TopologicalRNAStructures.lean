/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.Enumerative.LinearChordBubbles

/-!
# Genus-filtered topological RNA structures

Li and Reidys (2016) count RNA contact structures by the topological genus of their
fatgraphs. A diagram on `n` nucleotides is an involution `σ` of the backbone vertices
`Fin n = {0, …, n - 1}`: a vertex `i < σ i` carries the arc `(i, σ i)` and a fixed point is
unpaired. A linear chord diagram is a diagram on `2m` vertices without unpaired vertices,
`MetaMathlibExt.IsLinearChordDiagram m σ`. Contracting the backbone to one disk turns a
diagram into a one-vertex fatgraph whose boundary components are the cycles of `γ ∘ σ`, where
`γ = finRotate n` is the cyclic successor map. A cycle of a permutation of `Fin n` has at most
`n` elements, so `Diagram.boundaryCount` counts the cycles by their least elements, and
`Diagram.genus` reads the genus off Euler's formula
`2 - 2g = 1 - (number of arcs) + (number of boundary components)`.

A topological RNA structure with minimum arc-length `λ` and minimum stack-length `r` is a
diagram all of whose arcs have length at least `λ` and all of whose stacks (maximal runs
`(i, j), (i + 1, j - 1), …` of parallel arcs) have length at least `r`. Here:

* `structureCount g λ r n l` is the number `d_g(n, l)` of such structures of genus `g` on `n`
  nucleotides with `l` arcs, and `genFun g λ r` is the bivariate generating function
  `𝐃_g(x, y) = ∑ d_g(n, l) xⁿ yˡ` in `ℚ⟦x, y⟧` (`x = X 0`, `y = X 1`);
* `shapeSeries g` and `chordSeries g` are the generating functions `𝐒_g` and `𝐂_g`, by number
  of arcs, of shapes (linear chord diagrams with no `1`-arc and every stack of length one) and
  of linear chord diagrams of genus `g`;
* `polyA`, `polyB` and `discriminant` are the polynomials `𝐀 = 1 - x²y + (x²y)^r`,
  `𝐁 = (1 - x)𝐀 + (x²y)^r ∑_{i=0}^{λ-2} xⁱ` and `𝐁² - 4(x²y)^r 𝐀`, and `shapeArgument` and
  `chordArgument` are the two substitution arguments of the shape decomposition;
* `kappa g n` is `κ_g(n)`, defined by the Li–Reidys recursion, and `chordFormula g` and
  `shapeFormula g` are the closed forms of `𝐂_g` and `𝐒_g` in terms of it;
* `rho`, `theta`, `arcMean` and `arcVariance` are the dominant singularity `ρ(y)`,
  `θ(s) = ρ(eˢ)` and the constants `μ`, `σ²` of the central limit theorem, and `coeffAt`,
  `genFunValue` and `normalizedArcCDF` evaluate `[xⁿ] 𝐃_g(x, y)`, `𝐃_g(x, y)` and the
  distribution function of the normalized number of arcs.

The theorems of the source (the genus-`0` functional equation, the closed forms of `𝐂_g` and
`𝐒_g`, the shape decomposition, the singular expansion and the central limit theorem) are
stated in `WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted`.

## Main results

* `structureCount_eq_zero_of_lt`: `d_g(n, l) = 0` for `n < l`.
* `structureCount_zero_zero` and `constantCoeff_genFun`: `d_g(0, 0)` and the constant
  coefficient of `𝐃_g` are `1` for `g = 0` and `0` for `g ≥ 1`.
* `constantCoeff_shapeArgument`, `constantCoeff_chordArgument`, `hasSubst_shapeArgument` and
  `hasSubst_chordArgument`: for `r ≥ 1` both substitution arguments have constant coefficient
  `0`, so `PowerSeries.subst` into them is defined.
* `kappa_eq_zero_of_lt`, `kappa_eq_zero_of_le`, `kappa_nonneg` and `kappa_pos`: `κ_g(n)` is
  `0` for `n < 2g` and for `n ≥ 3g`, is nonnegative, and is positive for `g ≥ 1` and
  `2g ≤ n < 3g`.

## References

* T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956
  (2016), Sections 2–4.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures

open Finset

/-- **Diagram on `n` nucleotides** (Li–Reidys 2016, Section 2): an involution `σ` of the backbone
vertices `Fin n = {0, …, n - 1}`. A vertex `i` with `i < σ i` carries the arc `(i, σ i)` and a
vertex with `σ i = i` is unpaired. Vertices are numbered from `0`; the source numbers them
`1, …, n`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev Diagram (n : ℕ) : Type := {σ : Equiv.Perm (Fin n) // σ * σ = 1}

namespace Diagram

variable {n : ℕ}

/-- **Number of arcs of a diagram**: the number of vertices `i` with `i < σ i`, one for each arc
`(i, σ i)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def arcCount (σ : Diagram n) : ℕ :=
  (univ.filter fun i => i < σ.1 i).card

/-- **Boundary permutation of a diagram**: `γ ∘ σ`, where `γ = finRotate n` sends `i` to `i + 1`
for `i < n - 1` and `n - 1` to `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the fatgraph of a diagram). -/
def boundaryPerm (σ : Diagram n) : Equiv.Perm (Fin n) :=
  finRotate n * σ.1

/-- **Number of boundary components of a diagram**: the number of vertices `i` with
`i ≤ π ^ k i` for every `k < n`, where `π = σ.boundaryPerm`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the number `r` of boundary components). -/
def boundaryCount (σ : Diagram n) : ℕ :=
  (univ.filter fun i => ∀ k < n, i ≤ (σ.boundaryPerm ^ k) i).card

/-- **Genus of a diagram** (Li–Reidys 2016, Section 2): `(σ.arcCount + 1 - σ.boundaryCount) / 2`
in natural-number arithmetic: the source's `g = 1 - χ / 2` with `χ = v - e + r`, read with the
backbone contracted to one disk, `v = 1`, `e = σ.arcCount` and `r = σ.boundaryCount`. On `0`
nucleotides both counts are `0` and the genus is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def genus (σ : Diagram n) : ℕ :=
  (σ.arcCount + 1 - σ.boundaryCount) / 2

/-- **Minimum arc-length `λ`** (Li–Reidys 2016, Section 2): every arc `(i, σ i)` has length
`σ i - i ≥ λ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev HasMinArcLength (lam : ℕ) (σ : Diagram n) : Prop :=
  ∀ i, i < σ.1 i → lam ≤ (σ.1 i : ℕ) - i

/-- **Arc at given positions**: `(i, j)` is an arc of `σ`, that is `i < j < n` and `σ i = j`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsArcAt (σ : Diagram n) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < n), i < j ∧ σ.1 ⟨i, hi⟩ = ⟨j, hj⟩

/-- **Minimum stack-length `r`** (Li–Reidys 2016, Section 2): a stack is a maximal sequence
`(i, j), (i + 1, j - 1), …` of parallel arcs. For every arc `(i, j)` such that `(i - 1, j + 1)`
is not an arc (with `i = 0` allowed), the pairs `(i + t, j - t)` for `t < r` are all arcs. For
`r = 0` the condition is empty.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev HasMinStackLength (r : ℕ) (σ : Diagram n) : Prop :=
  ∀ i, i < σ.1 i → ¬ (1 ≤ (i : ℕ) ∧ σ.IsArcAt (i - 1) (σ.1 i + 1)) →
    ∀ t < r, σ.IsArcAt (i + t) (σ.1 i - t)

/-- **Topological RNA structure with minimum arc-length `λ` and minimum stack-length `r`**
(Li–Reidys 2016, Section 2, the `r`-canonical structures): `σ.HasMinArcLength λ` and
`σ.HasMinStackLength r`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsStructure (lam r : ℕ) (σ : Diagram n) : Prop :=
  σ.HasMinArcLength lam ∧ σ.HasMinStackLength r

/-- **Shape: chord diagram without `1`-arcs or stacked pairs** (Li–Reidys 2016, Section 2): a
diagram on `2m` vertices that is a linear chord
diagram (`MetaMathlibExt.IsLinearChordDiagram m σ`, no unpaired vertex), has no `1`-arc
(`σ.HasMinArcLength 2`), and in which every stack has length one: for no arc `(i, j)` is
`(i + 1, j - 1)` an arc.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsShape {m : ℕ} (σ : Diagram (2 * m)) : Prop :=
  MetaMathlibExt.IsLinearChordDiagram m σ.1 ∧ σ.HasMinArcLength 2 ∧
    ∀ i, i < σ.1 i → ¬ σ.IsArcAt (i + 1) (σ.1 i - 1)

/-- **A diagram has at most as many arcs as nucleotides**: `σ.arcCount ≤ n`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem arcCount_le (σ : Diagram n) : σ.arcCount ≤ n :=
  (card_filter_le _ _).trans (by simp)

end Diagram

/-- **Number `d_g(n, l)` of genus-`g` structures** (Li–Reidys 2016, Section 2): the number of
diagrams `σ` on `n` nucleotides with `σ.genus = g`, `σ.IsStructure λ r` and `l` arcs.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the numbers `d^{[r]}_{g,λ}(n, l)`). -/
def structureCount (g lam r n l : ℕ) : ℕ :=
  (univ.filter fun σ : Diagram n => σ.genus = g ∧ σ.IsStructure lam r ∧ σ.arcCount = l).card

/-- **Bivariate generating function `𝐃_g(x, y)`** (Li–Reidys 2016, Section 2):
`∑_{n, l} d_g(n, l) xⁿ yˡ` in `ℚ⟦x, y⟧`, with `x = X 0` and `y = X 1`: the coefficient at the
exponent `e` is `structureCount g λ r (e 0) (e 1)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the series `𝐃^{[r]}_{g,λ}(x, y)`). -/
def genFun (g lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun e => (structureCount g lam r (e 0) (e 1) : ℚ)

/-- **Number `s_g(m)` of shapes of genus `g` with `m` arcs** (Li–Reidys 2016, Section 2): the
number of shapes `σ` on `2m` vertices with `σ.genus = g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def shapeCount (g m : ℕ) : ℕ :=
  (univ.filter fun σ : Diagram (2 * m) => σ.IsShape ∧ σ.genus = g).card

/-- **Shape generating function `𝐒_g(x)`** (Li–Reidys 2016, Section 2): `∑_m s_g(m) xᵐ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def shapeSeries (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (shapeCount g m : ℚ)

/-- **Number `c_g(m)` of linear chord diagrams of genus `g` with `m` arcs** (Li–Reidys 2016,
Section 2): the number of diagrams `σ` on `2m` vertices with
`MetaMathlibExt.IsLinearChordDiagram m σ` and `σ.genus = g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def chordCount (g m : ℕ) : ℕ :=
  (univ.filter fun σ : Diagram (2 * m) =>
    MetaMathlibExt.IsLinearChordDiagram m σ.1 ∧ σ.genus = g).card

/-- **Chord-diagram generating function `𝐂_g(x)`** (Li–Reidys 2016, Section 2):
`∑_m c_g(m) xᵐ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def chordSeries (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (chordCount g m : ℚ)

/-- **Arc monomial `x²y`**: `X 0 ^ 2 * X 1` in `ℚ[x, y]`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def arcMonomial : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- **First genus-zero polynomial `𝐀(x, y)`** (Li–Reidys 2016, Theorem 5): `1 - x²y + (x²y)^r`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def polyA (r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  1 - arcMonomial + arcMonomial ^ r

/-- **Second genus-zero polynomial `𝐁(x, y)`** (Li–Reidys 2016, Theorem 5):
`(1 - x) 𝐀(x, y) + (x²y)^r ∑_{i=0}^{λ-2} xⁱ`, where the sum is empty for `λ ≤ 1`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def polyB (lam r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  (1 - MvPolynomial.X 0) * polyA r +
    arcMonomial ^ r * ∑ i ∈ range (lam - 1), MvPolynomial.X 0 ^ i

/-- **Discriminant `𝐁² - 4(x²y)^r 𝐀`** (Li–Reidys 2016, Theorems 5 and 8).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 5 and 8. -/
noncomputable def discriminant (lam r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  polyB lam r ^ 2 - 4 * arcMonomial ^ r * polyA r

/-- **Shape-inflation argument** (Li–Reidys 2016, Theorem 7):
`(x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1))` in `ℚ⟦x, y⟧`, with `𝐃_0 = genFun 0 λ r` and
`⁻¹` the power-series inverse (which is `0` for a series with constant coefficient `0`).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7, equation (7). -/
noncomputable def shapeArgument (lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r ^ 2 *
    (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
      ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
        (genFun 0 lam r ^ 2 - 1))⁻¹

/-- **Chord-diagram argument** (Li–Reidys 2016, Corollary 2): `(x²y)^r 𝐀 / 𝐁²` in `ℚ⟦x, y⟧`,
with `⁻¹` the power-series inverse.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2, equation (9). -/
noncomputable def chordArgument (lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((arcMonomial ^ r * polyA r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
    ((polyB lam r ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ)⁻¹

/-- **Coefficients `κ_g(n)`** (Li–Reidys 2016, Theorem 3, equation (2)): `κ_0(n) = 0`;
`κ_1(n)` is `1` for `n = 2` and `0` otherwise; and for `g ≥ 2`, in `ℚ`, `(n + 1) κ_g(n)` is
`(n - 1)(2n - 1)(2n - 3) κ_{g-1}(n - 2)` plus `2(2n - 1)(2n - 3)(2n - 5) κ_{g-1}(n - 3)`, where a
term whose index `n - 2` or `n - 3` is negative is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3, equation (2). -/
def kappa : ℕ → ℕ → ℚ
  | 0, _ => 0
  | 1, n => if n = 2 then 1 else 0
  | g + 2, n =>
    ((if 2 ≤ n then ((n : ℚ) - 1) * (2 * n - 1) * (2 * n - 3) * kappa (g + 1) (n - 2) else 0) +
      (if 3 ≤ n then 2 * (2 * (n : ℚ) - 1) * (2 * n - 3) * (2 * n - 5) * kappa (g + 1) (n - 3)
        else 0)) / (n + 1)

/-- **Central binomial series** `∑_k C(2k, k) xᵏ`, used here for the source's
`(1 - 4x)^{-1/2}`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 2 and 5. -/
def centralBinomSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => (k.centralBinom : ℚ)

/-- **Harer–Zagier series** (Li–Reidys 2016, Theorem 2):
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 - 4x)^{-(n + 1/2)}`, where `(1 - 4x)^{-(n + 1/2)}` is read as the
`(2n + 1)`-st power of `centralBinomSeries`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 2. -/
noncomputable def chordFormula (g : ℕ) : PowerSeries ℚ :=
  ∑ n ∈ Ico (2 * g) (3 * g),
    PowerSeries.C (kappa g n) * PowerSeries.X ^ n * centralBinomSeries ^ (2 * n + 1)

/-- **Huang–Reidys shape polynomial** (Li–Reidys 2016, Theorem 4):
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 4. -/
noncomputable def shapeFormula (g : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Ico (2 * g) (3 * g),
    Polynomial.C (kappa g n) * Polynomial.X ^ n * (1 + Polynomial.X) ^ (n + 1)

/-- **Coefficient `[xⁿ] 𝐃_g(x, y)` at complex `y`**: `∑_{l=0}^{n} d_g(n, l) yˡ`; the terms with
`l > n` are `0` by `structureCount_eq_zero_of_lt`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equation (11). -/
def coeffAt (g lam r n : ℕ) (y : ℂ) : ℂ :=
  ∑ l ∈ range (n + 1), (structureCount g lam r n l : ℂ) * y ^ l

/-- **Value `𝐃_g(x, y)` at complex arguments**: `∑' n, coeffAt g λ r n y * xⁿ` (Lean's `tsum`,
which is `0` when the series is not summable).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equation (10). -/
noncomputable def genFunValue (g lam r : ℕ) (x y : ℂ) : ℂ :=
  ∑' n, coeffAt g lam r n y * x ^ n

/-- **Least positive root `ρ(y)` of the discriminant** (Li–Reidys 2016, Theorem 8): for real
`y`, the infimum of the positive real `x` with `𝐁(x, y)² - 4(x²y)^r 𝐀(x, y) = 0` (Lean's
`sInf`, which is `0` when there is no such `x`).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 6 and 8. -/
noncomputable def rho (lam r : ℕ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ MvPolynomial.aeval ![x, y] (discriminant lam r) = 0}

/-- **Reparametrized root `θ(s) = ρ(eˢ)`** (Li–Reidys 2016, Theorem 9).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9. -/
noncomputable def theta (lam r : ℕ) (s : ℝ) : ℝ :=
  rho lam r (Real.exp s)

/-- **Arc density `μ`** (Li–Reidys 2016, Theorem 9, equation (13)): `μ = -θ'(0) / θ(0)`, with
`θ'` Lean's `deriv` (which is `0` where `θ` is not differentiable).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9, equation (13). -/
noncomputable def arcMean (lam r : ℕ) : ℝ :=
  -deriv (theta lam r) 0 / theta lam r 0

/-- **Arc variance constant `σ²`** (Li–Reidys 2016, Theorem 9, equation (13)):
`σ² = (θ'(0) / θ(0))² - θ''(0) / θ(0)`, with `θ'` and `θ''` iterated `deriv`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9, equation (13). -/
noncomputable def arcVariance (lam r : ℕ) : ℝ :=
  (deriv (theta lam r) 0 / theta lam r 0) ^ 2 - deriv (deriv (theta lam r)) 0 / theta lam r 0

/-- **Distribution function of the normalized number of arcs** (Li–Reidys 2016, Section 4): for a
uniformly random genus-`g` structure on `n` nucleotides, so that the number `𝕐_{g,n}` of arcs
has `P(𝕐_{g,n} = l) = d_g(n, l) / d_g(n)`, the probability
`P((𝕐_{g,n} - μ n) / √(n v) < t)`, that is

  `(∑_{l ≤ n, (l - μ n) / √(n v) < t} d_g(n, l)) / ∑_{l ≤ n} d_g(n, l)`

(Lean's division, `0` when there is no structure).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4 and Theorem 9, equation (12). -/
noncomputable def normalizedArcCDF (g lam r n : ℕ) (μ v t : ℝ) : ℝ :=
  (∑ l ∈ (range (n + 1)).filter (fun l : ℕ => ((l : ℝ) - μ * n) / Real.sqrt (n * v) < t),
      (structureCount g lam r n l : ℝ)) /
    ∑ l ∈ range (n + 1), (structureCount g lam r n l : ℝ)

/-- **No structure has more arcs than nucleotides**: `d_g(n, l) = 0` for `n < l`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4. -/
theorem structureCount_eq_zero_of_lt {g lam r n l : ℕ} (h : n < l) :
    structureCount g lam r n l = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun σ _ hσ => ?_)
  have := σ.arcCount_le
  omega

/-- **Coefficients of `𝐃_g`**: the coefficient of `genFun g λ r` at the exponent `e` is
`d_g(e 0, e 1)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem coeff_genFun (g lam r : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (genFun g lam r) = (structureCount g lam r (e 0) (e 1) : ℚ) :=
  rfl

/-- **Structures on no nucleotides**: for all `λ` and `r`, `d_g(0, 0)` is `1` for `g = 0` and `0`
otherwise.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem structureCount_zero_zero (g lam r : ℕ) :
    structureCount g lam r 0 0 = if g = 0 then 1 else 0 := by
  have hg : ∀ σ : Diagram 0, σ.genus = 0 := fun σ => by
    simp [Diagram.genus, Diagram.arcCount, Diagram.boundaryCount]
  have ha : ∀ σ : Diagram 0, σ.arcCount = 0 := fun σ => by simp [Diagram.arcCount]
  have key : ∀ σ : Diagram 0,
      (σ.genus = g ∧ σ.IsStructure lam r ∧ σ.arcCount = 0) ↔ g = 0 := fun σ =>
    ⟨fun h => h.1 ▸ hg σ, fun h => ⟨h ▸ hg σ, ⟨fun i => i.elim0, fun i => i.elim0⟩, ha σ⟩⟩
  unfold structureCount
  simp_rw [key]
  split_ifs with h
  · simp only [h, filter_true]
    rfl
  · simp [h]

/-- **Constant coefficient of `𝐃_g`**: for all `λ` and `r`, `𝐃_g(0, 0)` is `1` for `g = 0` and
`0` otherwise.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem constantCoeff_genFun (g lam r : ℕ) :
    MvPowerSeries.constantCoeff (genFun g lam r) = if g = 0 then 1 else 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFun]
  simp [structureCount_zero_zero]

private theorem constantCoeff_arcMonomial_pow {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff
      ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = 0 := by
  rw [MvPolynomial.coe_pow, map_pow, arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
    MvPolynomial.coe_X, MvPolynomial.coe_X, map_mul, map_pow, MvPowerSeries.constantCoeff_X]
  simp [zero_pow (by omega : r ≠ 0)]

/-- **Constant coefficient of the shape-inflation argument**: for every `λ` and every `r ≥ 1`,
the constant coefficient of `shapeArgument λ r` is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7. -/
theorem constantCoeff_shapeArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (shapeArgument lam r) = 0 := by
  rw [shapeArgument, map_mul, map_mul, constantCoeff_arcMonomial_pow hr, zero_mul, zero_mul]

/-- **Constant coefficient of the chord-diagram argument**: for every `λ` and every `r ≥ 1`, the
constant coefficient of `chordArgument λ r` is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2. -/
theorem constantCoeff_chordArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (chordArgument lam r) = 0 := by
  rw [chordArgument, MvPolynomial.coe_mul, map_mul, map_mul, constantCoeff_arcMonomial_pow hr,
    zero_mul, zero_mul]

/-- **The shape-inflation argument can be substituted**: for every `λ` and every `r ≥ 1`,
`PowerSeries.HasSubst (shapeArgument λ r)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7. -/
theorem hasSubst_shapeArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.HasSubst (shapeArgument lam r) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_shapeArgument lam hr)

/-- **The chord-diagram argument can be substituted**: for every `λ` and every `r ≥ 1`,
`PowerSeries.HasSubst (chordArgument λ r)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2. -/
theorem hasSubst_chordArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.HasSubst (chordArgument lam r) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_chordArgument lam hr)

/-- **`κ_g(n)` vanishes for `n < 2g`**: for all `g` and `n` with `n < 2g`, `κ_g(n) = 0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_eq_zero_of_lt : ∀ {g n : ℕ}, n < 2 * g → kappa g n = 0
  | 0, _, _ => rfl
  | 1, n, h => by
    simp only [kappa]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  | g + 2, n, h => by
    have h1 : n - 2 < 2 * (g + 1) := by omega
    have h2 : n - 3 < 2 * (g + 1) := by omega
    rw [kappa, kappa_eq_zero_of_lt h1, kappa_eq_zero_of_lt h2]
    simp

/-- **`κ_g(n)` vanishes for `n ≥ 3g`**: for all `g` and `n` with `3g ≤ n`, `κ_g(n) = 0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_eq_zero_of_le : ∀ {g n : ℕ}, 3 * g ≤ n → kappa g n = 0
  | 0, _, _ => rfl
  | 1, n, h => by
    simp only [kappa]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  | g + 2, n, h => by
    have h1 : 3 * (g + 1) ≤ n - 2 := by omega
    have h2 : 3 * (g + 1) ≤ n - 3 := by omega
    rw [kappa, kappa_eq_zero_of_le h1, kappa_eq_zero_of_le h2]
    simp

/-- **`κ_g(n)` is nonnegative**: for all `g` and `n`, `0 ≤ κ_g(n)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_nonneg : ∀ (g n : ℕ), 0 ≤ kappa g n
  | 0, _ => le_rfl
  | 1, n => by
    simp only [kappa]
    split_ifs <;> norm_num
  | g + 2, n => by
    have h1 := kappa_nonneg (g + 1) (n - 2)
    have h2 := kappa_nonneg (g + 1) (n - 3)
    rw [kappa]
    apply div_nonneg ?_ (by positivity)
    apply add_nonneg
    · split_ifs with h
      · have : (2 : ℚ) ≤ n := by exact_mod_cast h
        have a : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
        have b : (0 : ℚ) ≤ 2 * (n : ℚ) - 1 := by linarith
        have c : (0 : ℚ) ≤ 2 * (n : ℚ) - 3 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg a b) c) h1
      · exact le_rfl
    · split_ifs with h
      · have : (3 : ℚ) ≤ n := by exact_mod_cast h
        have b : (0 : ℚ) ≤ 2 * (n : ℚ) - 1 := by linarith
        have c : (0 : ℚ) ≤ 2 * (n : ℚ) - 3 := by linarith
        have d : (0 : ℚ) ≤ 2 * (n : ℚ) - 5 := by linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) b) c) d) h2
      · exact le_rfl

/-- **`κ_g(n)` is positive in its range** (Li–Reidys 2016, Theorem 3): for `g ≥ 1` and
`2g ≤ n < 3g`, `0 < κ_g(n)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3. -/
theorem kappa_pos : ∀ {g n : ℕ}, 1 ≤ g → 2 * g ≤ n → n < 3 * g → 0 < kappa g n
  | 0, _, h, _, _ => absurd h (by norm_num)
  | 1, n, _, h1, h2 => by
    have : n = 2 := by omega
    subst this
    simp [kappa]
  | g + 2, n, _, h1, h2 => by
    have n1 := kappa_nonneg (g + 1) (n - 2)
    have n2 := kappa_nonneg (g + 1) (n - 3)
    have hn : (3 : ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have a : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have b : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
    have c : (0 : ℚ) < 2 * (n : ℚ) - 3 := by linarith
    have d : (0 : ℚ) < 2 * (n : ℚ) - 5 := by linarith
    have p1 : (0 : ℚ) < ((n : ℚ) - 1) * (2 * n - 1) * (2 * n - 3) := by positivity
    have p2 : (0 : ℚ) < 2 * (2 * (n : ℚ) - 1) * (2 * n - 3) * (2 * n - 5) := by positivity
    rw [kappa]
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, ↓reduceIte]
    apply div_pos ?_ (by positivity)
    rcases (show (n ≤ 3 * (g + 1) + 1 ∧ 2 * (g + 1) ≤ n - 2) ∨ 2 * (g + 1) + 3 ≤ n by omega) with
      ⟨h3, h4⟩ | h3
    · have p := kappa_pos (g := g + 1) (n := n - 2) (by omega) h4 (by omega)
      have := mul_pos p1 p
      have := mul_nonneg p2.le n2
      linarith
    · have p := kappa_pos (g := g + 1) (n := n - 3) (by omega) (by omega) (by omega)
      have := mul_nonneg p1.le n1
      have := mul_pos p2 p
      linarith

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures
