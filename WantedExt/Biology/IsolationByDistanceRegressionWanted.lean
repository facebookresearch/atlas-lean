/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Rousset's isolation-by-distance regression

Demes sit at the points of the lattice $\mathbb{Z}$ (a linear habitat) or $\mathbb{Z}^2$ (a
two-dimensional habitat) at unit spacing, and each holds $N$ diploid individuals, that is $2N$
genes, so the population density is $D = N$. Each generation, every gene descends from a
parental gene whose deme lies at an offset drawn from a backward dispersal distribution $m$, and
mutates to a new allele with probability $\mu$ (infinite alleles). $Q(x)$ is the equilibrium
probability that two distinct genes in demes differing by $x$ are identical by descent, and
$F_{ST}(x) = (Q(0) - Q(x))/(1 - Q(x))$. Rousset (1997, Equations (7) and (8), p. 1221, and
pp. 1224–1225) derived, as large-distance approximations, that in the limit $\mu \to 0^+$ the
ratio $F_{ST}/(1 - F_{ST})$ grows like $r/(4D\sigma^2)$ with the distance $r$ on a line, and
like $\log r/(4\pi D\sigma^2)$ in two dimensions, where $\sigma^2$ is the axial variance of
dispersal.

## Main definitions

* IsDispersalKernel: a symmetric dispersal distribution whose lineage displacements reach
  every deme.
* IsEquilibriumIdentity: Malécot's equilibrium recursion for identity by descent, written
  with the one-generation transition of the displacement between two gene lineages.

## Main statements

* fstRatio_isolation_by_distance: the low-mutation limit of $F_{ST}/(1 - F_{ST})$ is
  asymptotic to $r/(4D\sigma^2)$ in one dimension and to $\log r/(4\pi D\sigma^2)$ in two.

## References

* F. Rousset, *Genetic differentiation and estimation of gene flow from F-statistics under
  isolation by distance*, Genetics 145 (1997), 1219–1228,
  https://doi.org/10.1093/genetics/145.4.1219.
* F. Rousset, *Genetic Structure and Selection in Subdivided Populations*, Monographs in
  Population Biology 40, Princeton University Press, Princeton, 2004 (not read; unverified).
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.IsolationByDistanceRegressionWanted

variable {G : Type*} [AddCommGroup G]

/-- **Backward dispersal distribution.** Let $G$ be an additive abelian group of deme offsets
(in the applications, the lattice $\mathbb{Z}$ or $\mathbb{Z}^2$ at unit spacing). A function
$m \colon G \to \mathbb{R}$, where $m(z)$ is the probability that the parent of a gene lives in
the deme at offset $z$ from the deme of the gene, is a dispersal distribution if $m(z) \ge 0$
for every $z \in G$, the series $\sum_{z \in G} m(z)$ converges to $1$, $m(-z) = m(z)$ for
every $z \in G$, and the differences $x - y$ of offsets $x, y \in G$ with $m(x) > 0$ and
$m(y) > 0$ generate $G$ as a group. The last condition says that the displacement between two
gene lineages, each moving each generation by an independent draw from $m$, can reach every
point of $G$.

Source: defined here; it formalizes the dispersal probabilities of F. Rousset, *Genetic
differentiation and estimation of gene flow from F-statistics under isolation by distance*,
Genetics 145 (1997), 1219–1228, https://doi.org/10.1093/genetics/145.4.1219 (Appendix,
Identity by descent, p. 1227, where $m_l$ is the probability that the parent of a gene in deme
$j$ lived in deme $j + l$), with the symmetry assumed on p. 1220 (symmetric dispersal on a
line, isotropic dispersal in the plane). The condition that the lineage displacements reach
every deme is added here. -/
def IsDispersalKernel (m : G → ℝ) : Prop :=
  (∀ z, 0 ≤ m z) ∧ HasSum m 1 ∧ (∀ z, m (-z) = m z) ∧
    AddSubgroup.closure {w | ∃ x y, 0 < m x ∧ 0 < m y ∧ w = x - y} = ⊤

/-- **Equilibrium identity by descent.** Let $G$ be an additive abelian group of deme offsets,
let $m \colon G \to \mathbb{R}$ (in the applications, a dispersal distribution), let $N$ be the
number of diploid individuals per deme (so $2N$ genes per deme), and let $\mu$ be the
probability that a gene mutates to a new allele in one generation (infinite alleles). For
$x, z \in G$ let $P(x, z) = \sum_{y \in G} m(y)\, m(y + z - x)$: if the demes of two genes
differ by $x$ (first minus second) and the parent of each gene lives at an independent offset
drawn from $m$, then the demes of the two parents differ by $z$ with probability $P(x, z)$.
A function $Q \colon G \to \mathbb{R}$, where $Q(x)$ is the probability that two distinct genes
in demes differing by $x$ are identical by descent, satisfies the equilibrium identity
conditions for $m$, $N$ and $\mu$ if $Q$ is bounded and Malécot's recursion
$Q(x) = (1 - \mu)^2 \bigl(\sum_{z \in G} P(x, z)\, Q(z) + P(x, 0)\,(1 - Q(0))/(2N)\bigr)$
holds for every $x \in G$. In words: neither gene mutates (probability $(1 - \mu)^2$), the
demes of their parents differ by $z$ with probability $P(x, z)$, and two genes whose parents
live in one deme descend from the same parental gene with probability $1/(2N)$. When $m$ is a
dispersal distribution and $Q$ is bounded, both series converge absolutely.

Source: F. Rousset, *Genetic differentiation and estimation of gene flow from F-statistics
under isolation by distance*, Genetics 145 (1997), 1219–1228,
https://doi.org/10.1093/genetics/145.4.1219 (Appendix, Identity by descent, Equation (A1),
p. 1227), which credits the recursion to Malécot (1951). For $G = \mathbb{Z}$, Equation (A1)
is the recursion above term by term, with $\theta_j = Q(j)$, $\gamma = (1 - \mu)^2$ (the paper
writes $u$ for $\mu$) and $z = x + l$; the paper treats the two-dimensional torus in the same
way through its solution, Equation (A5). The probability $1/(2N)$ for $N$ diploid individuals
per deme is stated on p. 1220. The boundedness condition and the formulation through the
lineage-displacement kernel $P$ are defined here. -/
def IsEquilibriumIdentity (m : G → ℝ) (N : ℕ) (μ : ℝ) (Q : G → ℝ) : Prop :=
  let P : G → G → ℝ := fun x z => ∑' y, m y * m (y + (z - x))
  (∃ C, ∀ x, |Q x| ≤ C) ∧
    ∀ x, Q x = (1 - μ) ^ 2 * (∑' z, P x z * Q z + P x 0 * (1 - Q 0) / (2 * (N : ℝ)))

/-- **Rousset's isolation-by-distance regression, as a statement to prove.** Let $N \ge 1$,
and let each deme of the lattice, at unit spacing, hold $N$ diploid individuals, so that the
population density is $D = N$. For $0 < \mu < 1$ and a deme offset $x$, write
$F_\mu(x) = (Q_\mu(0) - Q_\mu(x))/(1 - Q_\mu(x))$ for the pairwise $F_{ST}$ between demes at
offset $x$, where $Q_\mu(x)$ is the probability that two distinct genes in demes at offset $x$
are identical by descent.

1. On the line $\mathbb{Z}$, let $m$ be a dispersal distribution (nonnegative, symmetric, of
   total mass one, with lineage displacements reaching every deme) whose axial variance
   $\sigma^2 = \sum_z m(z)\, z^2$ converges, and for every $0 < \mu < 1$ let $Q_\mu$ satisfy the
   equilibrium identity conditions for $m$, $N$ and $\mu$ (bounded, and a solution of Malécot's
   recursion with mutation probability $\mu$). Then for every $x \in \mathbb{Z}$ the ratio
   $F_\mu(x)/(1 - F_\mu(x))$ converges, as $\mu \to 0^+$, to a limit $L(x)$, and
   $L(r)/r \to 1/(4D\sigma^2)$ as $r \to \infty$ along the positive integers.
2. On the plane $\mathbb{Z}^2$, let $m$ be a dispersal distribution with
   $\sum_z m(z)\, z_1^2 = \sum_z m(z)\, z_2^2 = \sigma^2$ and $\sum_z m(z)\, z_1 z_2 = 0$, and
   let $Q_\mu$ be as above. Then for every $x \in \mathbb{Z}^2$ the ratio
   $F_\mu(x)/(1 - F_\mu(x))$ converges as $\mu \to 0^+$ to a limit $L(x)$, and
   $L(x)/\log\lVert x\rVert \to 1/(4\pi D\sigma^2)$ as $x$ leaves every finite set, where
   $\lVert x\rVert$ is the Euclidean length.

The hypothesis $N \ge 1$ is the setting of the source (p. 1220). With no individuals per deme, the
convention that division by zero gives zero makes the recursion force $Q_\mu = 0$, so both
sides of each limit would be $0$.

Source: F. Rousset, *Genetic differentiation and estimation of gene flow from F-statistics
under isolation by distance*, Genetics 145 (1997), 1219–1228,
https://doi.org/10.1093/genetics/145.4.1219. The ratio $F_\mu(x)$ is the paper's
$\beta_j = (\theta_0 - \theta_j)/(1 - \theta_j)$ (p. 1220, section on $F_{ST}$ and related
quantities), written with probabilities of identity by descent; the paper reserves $F_{ST}$
for the same expression in probabilities of identity in state, which are the same
probabilities under infinite alleles. On the infinite line and plane, Equations (5) and (6)
(pp. 1220–1221) approximate $\beta/(1 - \beta)$, and their low-mutation limits, written as
$C_{ST}/(1 - C_{ST})$ (see Equation (A8), p. 1228), are Equations (7) and (8) (p. 1221):
$A_1/(4N\sigma) + j/(4N\sigma^2)$ at distance $j$ on the line, and
$(\ln(r/\sigma) - 0.116 + 2\pi A_2)/(4N\pi\sigma^2)$ at Euclidean distance $r$ in the plane,
where $A_1$ and $A_2$ are constants of the dispersal distribution. The slope
$1/(4N\pi\sigma^2)$ in the plane and the density $D = N$ at unit spacing are stated on
p. 1224, and the inverse slope $4D\sigma^2$ on the line on p. 1225. The paper assumes
symmetric dispersal on a line and isotropic dispersal in the plane, with $\sigma^2$ the axial
variance (p. 1220); in the plane the statement assumes only equal axial second moments and no
covariance. The source derives these slopes as large-distance approximations (Discussion,
p. 1225); it does not prove the exact limits as stated. -/
theorem_wanted fstRatio_isolation_by_distance (N : ℕ) (_hN : 1 ≤ N) :
    (∀ (m : ℤ → ℝ) (σ2 : ℝ) (Q : ℝ → ℤ → ℝ), IsDispersalKernel m →
      HasSum (fun z => m z * (z : ℝ) ^ 2) σ2 →
      (∀ μ : ℝ, 0 < μ → μ < 1 → IsEquilibriumIdentity m N μ (Q μ)) →
      ∃ L : ℤ → ℝ,
        (∀ x, Tendsto (fun μ : ℝ => let F := (Q μ 0 - Q μ x) / (1 - Q μ x); F / (1 - F))
          (𝓝[>] 0) (𝓝 (L x))) ∧
        Tendsto (fun r : ℕ => L (r : ℤ) / (r : ℝ)) atTop
          (𝓝 (1 / (4 * (N : ℝ) * σ2)))) ∧
    (∀ (m : ℤ × ℤ → ℝ) (σ2 : ℝ) (Q : ℝ → ℤ × ℤ → ℝ), IsDispersalKernel m →
      HasSum (fun z => m z * (z.1 : ℝ) ^ 2) σ2 →
      HasSum (fun z => m z * (z.2 : ℝ) ^ 2) σ2 →
      HasSum (fun z => m z * ((z.1 : ℝ) * (z.2 : ℝ))) 0 →
      (∀ μ : ℝ, 0 < μ → μ < 1 → IsEquilibriumIdentity m N μ (Q μ)) →
      ∃ L : ℤ × ℤ → ℝ,
        (∀ x, Tendsto (fun μ : ℝ => let F := (Q μ 0 - Q μ x) / (1 - Q μ x); F / (1 - F))
          (𝓝[>] 0) (𝓝 (L x))) ∧
        Tendsto (fun x : ℤ × ℤ => L x / Real.log (Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)))
          cofinite (𝓝 (1 / (4 * Real.pi * (N : ℝ) * σ2))))

end WantedExt.Biology.IsolationByDistanceRegressionWanted
