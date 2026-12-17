/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Ewens
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import MathlibExt.MeasureTheory.Measure.Lebesgue.SolidAngle
public import MathlibExt.Probability.ChineseRestaurant
public import MathlibExt.Probability.Distributions.DirichletMultinomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Competitive systems and community ecology

This module states, as targets to prove, twelve results on competitive population dynamics and
community ecology. Throughout, the standard simplex of $\mathbb R^n$ is
$\Delta^{n-1} = \{x \in \mathbb R^n : x_i \ge 0 \text{ for every } i, \ \sum_i x_i = 1\}$, the
closed positive orthant is the set of vectors with nonnegative coordinates, and a solution on
$[0, \infty)$ of $\dot x = F(x)$ is a curve $x : \mathbb R \to \mathbb R^n$ that is
differentiable at every time $t \ge 0$ with derivative $F(x(t))$.

1. Smale's embedding theorem: every smooth vector field on the simplex that is tangent to it is
   the restriction of a totally competitive, dissipative Kolmogorov system for which the simplex
   is forward invariant and attracts every nonzero orbit of the closed orthant.
2. Hirsch's carrying simplex of a totally competitive Lotka–Volterra system, and Zeeman's
   classification of the stable three-species systems into $33$ classes.
3. The Poincaré–Bendixson theorem for three-dimensional competitive systems.
4. MacArthur's minimization principle for the Lotka–Volterra system of consumers sharing
   resources.
5. MacArthur and Wilson's island biogeography: the equilibrium number of species of the
   immigration–extinction equation, and the binomial stationary law of the linear stochastic
   island model.
6. Hubbell's neutral local community with immigration and Etienne's sampling formula.
7. Rohr, Saavedra and Bascompte's structural stability of feasible communities.
8. The phase transition of the contact process on $\mathbb Z^d$ compared with its mean-field
   equation, and the sign of the speed of a bistable reaction–diffusion front.

Scope: the fast-stirring limit of particle systems of Durrett and Neuhauser (1994) and the
coexistence regions of the spatial competition model of Neuhauser and Pacala (1999) are not
stated in this module.

## References

* S. Smale, *On the differential equations of species in competition*, J. Math. Biol. 3 (1976),
  5–7 (not read; unverified).
* M. W. Hirsch, *Systems of differential equations which are competitive or cooperative: III.
  Competing species*, Nonlinearity 1 (1988), 51–71 (not read; unverified).
* M. L. Zeeman, *Hopf bifurcations in competitive three-dimensional Lotka–Volterra systems*,
  Dynamics and Stability of Systems 8 (1993), 189–217 (not read; unverified).
* M. W. Hirsch, *Systems of differential equations which are competitive or cooperative I: limit
  sets*, SIAM J. Math. Anal. 13 (1982), 167–179 (not read; unverified).
* M. W. Hirsch, *Systems of differential equations that are competitive or cooperative IV:
  structural stability in three-dimensional systems*, SIAM J. Math. Anal. 21 (1990),
  1225–1234 (not read; unverified).
* H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs 41, American Mathematical Society,
  Providence, 1995, Chapter 3 (not read; unverified).
* M. W. Hirsch and H. L. Smith, *Monotone dynamical systems*, in Handbook of Differential
  Equations: Ordinary Differential Equations, vol. 2, Elsevier, Amsterdam, 2005, 239–357 (read in
  the authors' preprint of 22 November 2004, whose page numbers are cited).
* M. W. Hirsch, *On existence and uniqueness of the carrying simplex for competitive dynamical
  systems*, arXiv:0801.2171v1, 2008.
* J. Jiang and L. Niu, *On the validity of Zeeman's classification for three dimensional
  competitive differential equations with linearly determined nullclines*, J. Differential
  Equations 263 (2017), 7753–7781 (read in the authors' accepted manuscript).
* J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press, Cambridge, 1998 (not read; unverified).
* R. H. MacArthur, *Species packing and competitive equilibrium for many species*, Theor. Popul.
  Biol. 1 (1970), 1–11 (p. 1 read; the rest not read).
* R. Marsland III, W. Cui and P. Mehta, *The minimum environmental perturbation principle: a new
  perspective on niche theory*, The American Naturalist 196 (2020), 291–305.
* R. H. MacArthur and E. O. Wilson, *An equilibrium theory of insular zoogeography*, Evolution 17
  (1963), 373–387 (not read; unverified).
* R. H. MacArthur and E. O. Wilson, *The Theory of Island Biogeography*, Monographs in Population
  Biology 1, Princeton University Press, Princeton, 1967 (not read; unverified).
* F. Massol, M. Dubart, V. Calcagno, K. Cazelles, C. Jacquet, S. Kéfi and D. Gravel, *Island
  biogeography of food webs*, Advances in Ecological Research 56 (2017), 183–262.
* S. P. Hubbell, *The Unified Neutral Theory of Biodiversity and Biogeography*, Monographs in
  Population Biology 32, Princeton University Press, Princeton, 2001 (not read; unverified).
* R. S. Etienne, *A new sampling formula for neutral biodiversity*, Ecology Letters 8 (2005),
  253–260 (not read; unverified).
* R. S. Etienne and H. Olff, *Confronting different models of community structure to
  species-abundance data: a Bayesian model comparison*, Ecology Letters 8 (2005), 493–504.
* R. S. Etienne, D. Alonso and A. J. McKane, *The zero-sum assumption in neutral biodiversity
  theory*, J. Theor. Biol. 248 (2007), 522–536.
* W. J. Ewens, *The sampling theory of selectively neutral alleles*, Theor. Popul. Biol. 3
  (1972), 87–112 (not read; unverified).
* R. P. Rohr, S. Saavedra and J. Bascompte, *On the structural stability of mutualistic systems*,
  Science 345 (2014), 1253497 (not read; unverified).
* S. Saavedra, R. P. Rohr, J. Bascompte, O. Godoy, N. J. B. Kraft and J. M. Levine, *A structural
  approach for understanding multispecies coexistence*, Ecological Monographs 87 (2017), 470–486
  (read with its Appendix S3).
* C. Song, R. P. Rohr and S. Saavedra, *A guideline to study the feasibility domain of
  multi-trophic and changing ecological communities*, J. Theor. Biol. 450 (2018), 30–36.
* B. S. Goh, *Global stability in many-species systems*, The American Naturalist 111 (1977),
  135–143 (not read; unverified).
* R. Durrett and S. A. Levin, *The importance of being discrete (and spatial)*, Theor. Popul.
  Biol. 46 (1994), 363–394 (not read; unverified).
* R. Durrett and C. Neuhauser, *Particle systems and reaction-diffusion equations*, Ann. Probab.
  22 (1994), 289–333 (not read; unverified).
* C. Neuhauser and S. W. Pacala, *An explicitly spatial version of the Lotka–Volterra model with
  interspecific competition*, Ann. Appl. Probab. 9 (1999), 1226–1259 (not read; unverified).
* T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. 2 (1974), 969–988
  (not read; unverified).
* R. Holley and T. M. Liggett, *The survival of contact processes*, Ann. Probab. 6 (1978),
  198–206 (not read; unverified).
* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften
  276, Springer, New York, 1985, Chapter VI (not read; unverified).
* C. Bezuidenhout and G. Grimmett, *The critical contact process dies out*, Ann. Probab. 18
  (1990), 1462–1482 (not read; unverified).
* T. M. Liggett, *T. E. Harris' contributions to interacting particle systems and percolation*,
  Ann. Probab. 39 (2011), 407–416.
* R. Durrett, *Crabgrass, measles, and gypsy moths: an introduction to modern probability*, Bull.
  Amer. Math. Soc. 18 (1988), 117–143.
* J. E. Steif and M. Warfheimer, *The critical contact process in a randomly evolving environment
  dies out*, ALEA Lat. Am. J. Probab. Math. Stat. 4 (2008), 337–357.
* R. Durrett, *Stochastic spatial models*, SIAM Rev. 41 (1999), 677–718.
* D. G. Aronson and H. F. Weinberger, *Nonlinear diffusion in population genetics, combustion,
  and nerve pulse propagation*, in Partial Differential Equations and Related Topics, Lecture
  Notes in Mathematics, Springer, 1975, 5–49 (not read; unverified).
* P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to
  travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361
  (not read; unverified).
* T. Giletti, *Propagating fronts and terraces in multistable reaction-diffusion equations*,
  Journées Équations aux Dérivées Partielles (2023), exposé VI.
* J. Xin, *Front propagation in heterogeneous media*, SIAM Rev. 42 (2000), 161–230.
-/

@[expose] public section

open Filter Topology Matrix
open scoped ContDiff

namespace WantedExt.Biology.CompetitiveCommunityEcologyWanted

open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex)
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant (crpProb blockSizes)
open MathlibExt.Biology.PopulationGenetics.Ewens (ewensProb)

/-! ## Kolmogorov and Lotka–Volterra systems -/

/-- **Positive equilibrium of a Lotka–Volterra system.** Let $r \in \mathbb R^n$ and let
$A = (a_{ij})$ be a real $n \times n$ matrix. The Lotka–Volterra system
$\dot x_i = x_i (r_i - \sum_j a_{ij} x_j)$ has a positive equilibrium when there is a vector
$x \in \mathbb R^n$ with $x_i > 0$ for every $i$ and $A x = r$.

Source: J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge
University Press, Cambridge, 1998, §5.1, p. 42, and §5.2, Interior rest points, pp. 43–45
(not read; unverified), credited for the interior rest point of the Lotka–Volterra equation. For
the sign convention used here the notion is stated in S. Saavedra, R. P. Rohr, J. Bascompte,
O. Godoy, N. J. B. Kraft and J. M. Levine, *A structural approach for understanding multispecies
coexistence*, Ecological Monographs 87 (2017), 470–486, Appendix S3: an equilibrium of
$\dot N_i = N_i f_i(N)$ is feasible when $N_i > 0$ for every $i$ (first paragraph), applied there
to $f_i(N) = r_i - \sum_j \alpha_{ij} N_j$. -/
def HasPositiveEquilibrium {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = r

/-! ## Smale's embedding theorem for competitive systems -/

/-- **Smale's embedding theorem for competitive systems, as a statement to prove.** Let
$\Delta^{n-1} = \{x \in \mathbb R^n : x_i \ge 0 \text{ for every } i, \ \sum_i x_i = 1\}$ be the
standard simplex, and let $g : \mathbb R^n \to \mathbb R^n$ be infinitely differentiable with
$\sum_i x_i g_i(x) = 0$ for every $x \in \Delta^{n-1}$, so that the vector field
$(x_1 g_1(x), \dots, x_n g_n(x))$ is tangent to $\Delta^{n-1}$. Then there is an infinitely
differentiable map $M : \mathbb R^n \to \mathbb R^n$ with the following properties, where a
solution on $[0, \infty)$ of the Kolmogorov system $\dot x_i = x_i M_i(x)$ is a curve
$x : \mathbb R \to \mathbb R^n$ that is differentiable at every time $t \ge 0$ with derivative
$(x_1(t) M_1(x(t)), \dots, x_n(t) M_n(x(t)))$:

1. $\partial M_i / \partial x_j (x) < 0$ for all $i$, $j$ and every $x$ with nonnegative
   coordinates;
2. there is $R \in \mathbb R$ such that $M_i(x) < 0$ for every $i$ whenever $x$ has nonnegative
   coordinates and $\sum_i x_i > R$;
3. $M(x) = g(x)$ for every $x \in \Delta^{n-1}$;
4. every solution on $[0, \infty)$ with $x(0) \in \Delta^{n-1}$ satisfies $x(t) \in \Delta^{n-1}$
   for every $t \ge 0$;
5. every solution on $[0, \infty)$ whose initial point $x(0)$ has nonnegative coordinates and is
   not $0$ satisfies $\sum_i x_i(t) \to 1$ as $t \to \infty$.

Source: S. Smale, *On the differential equations of species in competition*, J. Math. Biol. 3
(1976), 5–7 (not read; unverified), credited for the construction, as presented in M. W. Hirsch
and H. L. Smith, *Monotone dynamical systems*, in Handbook of Differential Equations: Ordinary
Differential Equations, vol. 2, Elsevier, Amsterdam, 2005, 239–357, §3.5, Smale's construction,
equations (3.6) to (3.8), pp. 60–61 of the authors' preprint of 22 November 2004. That section
builds $M_i(x) = 1 - S(x) + \eta \, p(S(x)) g_i(x)$, with $S(x) = \sum_j x_j$, a smooth cutoff $p$
that is $1$ near $1$ and vanishes outside $[1/2, 3/2]$, and a small constant $\eta > 0$, and shows
clauses 1, 4 and 5, with $M = \eta g$ on the simplex. Dividing $M$ by $\eta$, which gives clause 3
and keeps the other clauses, and clause 2 for this $M$ (with $R = 3/2$) are derived here, as is the
description of the vector field through $g$. -/
theorem_wanted smale_competitive_embedding {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (hg : ContDiff ℝ ∞ g) (htan : ∀ x ∈ simplex n, ∑ i, x i * g x i = 0) :
    ∃ M : (Fin n → ℝ) → Fin n → ℝ,
      let F : (Fin n → ℝ) → Fin n → ℝ := fun x i => x i * M x i
      ContDiff ℝ ∞ M ∧
      (∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ i j, fderiv ℝ M x (Pi.single j 1) i < 0) ∧
      (∃ R : ℝ, ∀ x ∈ Set.Ici (0 : Fin n → ℝ), R < ∑ i, x i → ∀ i, M x i < 0) ∧
      (∀ x ∈ simplex n, M x = g x) ∧
      (∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
        x 0 ∈ simplex n → ∀ t, 0 ≤ t → x t ∈ simplex n) ∧
      ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
        x 0 ∈ Set.Ici 0 → x 0 ≠ 0 → Tendsto (fun t => ∑ i, x t i) atTop (𝓝 1)

/-! ## Hirsch's carrying simplex and Zeeman's classification -/

/-- **Hirsch's carrying simplex theorem for Lotka–Volterra systems, as a statement to prove.**
Let $r \in \mathbb R^n$ with $r_i > 0$ for every $i$, and let $A = (a_{ij})$ be a real
$n \times n$ matrix with $a_{ij} > 0$ for all $i$, $j$. For the Lotka–Volterra system
$\dot x_i = x_i (r_i - \sum_j a_{ij} x_j)$, a solution on $[0, \infty)$ is a curve
$x : \mathbb R \to \mathbb R^n$ that is differentiable at every time $t \ge 0$ with derivative
$\bigl(x_i(t) (r_i - \sum_j a_{ij} x_j(t))\bigr)_i$, and a solution for all times is a curve with
this property at every real $t$. Let
$\Delta^{n-1} = \{u \in \mathbb R^n : u_i \ge 0 \text{ for every } i, \ \sum_i u_i = 1\}$ be the
standard simplex. Then there is a function $\rho : \mathbb R^n \to \mathbb R$, continuous on
$\Delta^{n-1}$ and positive at every point of $\Delta^{n-1}$, such that the set
$\Sigma = \{\rho(u) u : u \in \Delta^{n-1}\}$ satisfies:

1. if $p, q \in \Sigma$ and $p_i \le q_i$ for every $i$, then $p = q$;
2. every solution on $[0, \infty)$ with $x(0) \in \Sigma$ satisfies $x(t) \in \Sigma$ for every
   $t \ge 0$;
3. for every solution $x$ on $[0, \infty)$ whose initial point $x(0)$ has nonnegative
   coordinates and is not $0$, there is a solution $y$ for all times with $y(t) \in \Sigma$ for
   every real $t$ and $x(t) - y(t) \to 0$ as $t \to \infty$.

Source: M. W. Hirsch, *Systems of differential equations which are competitive or cooperative:
III. Competing species*, Nonlinearity 1 (1988), 51–71 (not read; unverified), credited for the
carrying simplex, as presented in M. W. Hirsch and H. L. Smith, *Monotone dynamical systems*, in
Handbook of Differential Equations: Ordinary Differential Equations, vol. 2, Elsevier, Amsterdam,
2005, 239–357, §3.6, Theorem 3.18, pp. 61–62 of the authors' preprint of 22 November 2004: for
$\dot x_i = x_i M_i(x)$ with $\partial M_i / \partial x_j < 0$, $M_i(0) > 0$ and $M_i(x) < 0$ for
large $x$, there is a compact invariant set that attracts every nonzero point of the closed
orthant, is unordered (clause 1) and is mapped homeomorphically onto the standard simplex by
radial projection; and in M. W. Hirsch, *On existence and uniqueness of the carrying simplex for
competitive dynamical systems*, arXiv:0801.2171v1, 2008, section Carrying simplices, p. 2, whose
property (CS2), that every trajectory other than the origin is asymptotic to one in the carrying
simplex, is the asymptotic phase of clause 3, with the Lotka–Volterra case in Example 10,
pp. 9–10. The application of
Theorem 3.18 to $M_i(x) = r_i - \sum_j a_{ij} x_j$ and the description of the carrying simplex
as the radial graph of a function on the standard simplex are derived here. -/
theorem_wanted hirsch_carrying_simplex {n : ℕ} (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i) (hA : ∀ i j, 0 < A i j) :
    let F : (Fin n → ℝ) → Fin n → ℝ := fun x i => x i * (r i - (A *ᵥ x) i)
    ∃ ρ : (Fin n → ℝ) → ℝ,
      let carrier : Set (Fin n → ℝ) := (fun u => ρ u • u) '' simplex n
      ContinuousOn ρ (simplex n) ∧ (∀ u ∈ simplex n, 0 < ρ u) ∧
      (∀ p ∈ carrier, ∀ q ∈ carrier, p ≤ q → p = q) ∧
      (∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
        x 0 ∈ carrier → ∀ t, 0 ≤ t → x t ∈ carrier) ∧
      ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
        x 0 ∈ Set.Ici 0 → x 0 ≠ 0 →
        ∃ y : ℝ → Fin n → ℝ, (∀ t, HasDerivAt y (F (y t)) t) ∧
          (∀ t, y t ∈ carrier) ∧ Tendsto (fun t => x t - y t) atTop (𝓝 0)

/-- **Stability of a three-species Lotka–Volterra system in Zeeman's sense.** Let
$r \in \mathbb R^3$ and let $A = (a_{ij})$ be a real $3 \times 3$ matrix. For species $i \ne j$
put $\beta_{ij} = r_i a_{jj} - a_{ij} r_j$ and $D_{ij} = a_{ii} a_{jj} - a_{ij} a_{ji}$, and let
$q^{ij} \in \mathbb R^3$ have coordinates $q^{ij}_i = \beta_{ij} / D_{ij}$,
$q^{ij}_j = \beta_{ji} / D_{ij}$ and $0$ in the remaining coordinate, a quotient with
denominator $0$ being read as $0$. For distinct species $i$, $j$, $k$ put
$\gamma_{ijk} = r_k - \sum_l a_{kl} q^{ij}_l$. The system is stable when $\beta_{ij} \ne 0$ for
all $i \ne j$, and $\gamma_{ijk} \ne 0$ for all distinct $i$, $j$, $k$ such that $\beta_{ij}$
and $\beta_{ji}$ have the same sign, the sign of a real number being $-1$, $0$ or $1$.

Source: the notion of stability is credited to M. L. Zeeman, *Hopf bifurcations in competitive
three-dimensional Lotka–Volterra systems*, Dynamics and Stability of Systems 8 (1993), 189–217
(not read; unverified), as presented, under the name nullcline stability, in J. Jiang and
L. Niu, *On the validity of Zeeman's classification for three dimensional competitive
differential equations with linearly determined nullclines*, J. Differential Equations 263
(2017), 7753–7781, §2.2, Proposition 2.3 and Remark 2.2, whose systems include the
Lotka–Volterra system as the case $f_i(r, y) = r - y$ (§1). Proposition 2.3 characterizes
stability by the nonvanishing of the transversal signs at the axial equilibria and at the planar
equilibria that exist. The encoding of these signs by the numbers $\beta_{ij}$, which are the
numbers $\gamma_{ji}$ of Remark 2.2, and $\gamma_{ijk}$ is derived here. -/
def IsZeemanStable (r : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let axial : Fin 3 → Fin 3 → ℝ := fun i j => r i * A j j - A i j * r j
  let planar : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j l =>
    if l = i then axial i j / (A i i * A j j - A i j * A j i)
    else if l = j then axial j i / (A i i * A j j - A i j * A j i)
    else 0
  let edge : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => r k - (A *ᵥ planar i j) k
  (∀ i j, i ≠ j → axial i j ≠ 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      SignType.sign (axial i j) = SignType.sign (axial j i) → edge i j k ≠ 0

/-- **Equivalence of three-species Lotka–Volterra systems in Zeeman's sense.** For
$r \in \mathbb R^3$ and a real $3 \times 3$ matrix $A = (a_{ij})$, define $\beta_{ij}$,
$D_{ij}$, $q^{ij}$ and $\gamma_{ijk}$ as follows: for species $i \ne j$,
$\beta_{ij} = r_i a_{jj} - a_{ij} r_j$, $D_{ij} = a_{ii} a_{jj} - a_{ij} a_{ji}$, and
$q^{ij} \in \mathbb R^3$ has coordinates $q^{ij}_i = \beta_{ij} / D_{ij}$,
$q^{ij}_j = \beta_{ji} / D_{ij}$ and $0$ in the remaining coordinate, a quotient with
denominator $0$ being read as $0$; for distinct $i$, $j$, $k$,
$\gamma_{ijk} = r_k - \sum_l a_{kl} q^{ij}_l$. The boundary data of $(r, A)$ is the pair of
arrays of signs (each $-1$, $0$ or $1$) whose first array has entry $\operatorname{sign}
\beta_{ij}$ at $(i, j)$ for $i \ne j$ and $0$ at $(i, i)$, and whose second array has entry
$\operatorname{sign} \gamma_{ijk}$ at $(i, j, k)$ when $i$, $j$, $k$ are distinct and
$\beta_{ij}$ and $\beta_{ji}$ have the same sign, and $0$ at every other $(i, j, k)$. A system
$(r, A)$ is equivalent to a system $(r', A')$ when there is a permutation $\sigma$ of the three
species such that the boundary data of $(r', A')$ equals the boundary data of the relabelled
system with growth rates $r_{\sigma(i)}$ and matrix entries $a_{\sigma(i) \sigma(j)}$.

Source: the classification by boundary data is credited to M. L. Zeeman, *Hopf bifurcations in
competitive three-dimensional Lotka–Volterra systems*, Dynamics and Stability of Systems 8
(1993), 189–217 (not read; unverified), as presented, under the name nullcline equivalence, in
J. Jiang and L. Niu, *On the validity of Zeeman's classification for three dimensional
competitive differential equations with linearly determined nullclines*, J. Differential
Equations 263 (2017), 7753–7781, §2.2: two systems are nullcline equivalent when they have the
same transversal signs at the axial equilibria and at the planar equilibria that exist, modulo a
permutation of the indices. Its encoding by the sign arrays above is derived here. -/
def ZeemanEquivalent (p q : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let bd : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ →
      (Fin 3 → Fin 3 → SignType) × (Fin 3 → Fin 3 → Fin 3 → SignType) := fun r A =>
    let axial : Fin 3 → Fin 3 → ℝ := fun i j => r i * A j j - A i j * r j
    let planar : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j l =>
      if l = i then axial i j / (A i i * A j j - A i j * A j i)
      else if l = j then axial j i / (A i i * A j j - A i j * A j i)
      else 0
    let edge : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => r k - (A *ᵥ planar i j) k
    (fun i j => if i = j then 0 else SignType.sign (axial i j),
      fun i j k =>
        if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
            SignType.sign (axial i j) = SignType.sign (axial j i) then
          SignType.sign (edge i j k)
        else 0)
  ∃ σ : Equiv.Perm (Fin 3), bd q.1 q.2 = bd (p.1 ∘ σ) (p.2.submatrix σ σ)

/-- **Zeeman's classification of three-dimensional competitive Lotka–Volterra systems, as a
statement to prove.** Consider the systems $(r, A)$ with $r \in \mathbb R^3$, $r_i > 0$ for every
$i$, and $A = (a_{ij})$ a real $3 \times 3$ matrix with $a_{ij} > 0$ for all $i$, $j$, and the
Lotka–Volterra system $\dot x_i = x_i (r_i - \sum_j a_{ij} x_j)$. For species $i \ne j$ put
$\beta_{ij} = r_i a_{jj} - a_{ij} r_j$ and $D_{ij} = a_{ii} a_{jj} - a_{ij} a_{ji}$, let
$q^{ij} \in \mathbb R^3$ have coordinates $q^{ij}_i = \beta_{ij} / D_{ij}$,
$q^{ij}_j = \beta_{ji} / D_{ij}$ and $0$ in the remaining coordinate (a quotient by $0$ is read
as $0$), and for distinct $i$, $j$, $k$ put $\gamma_{ijk} = r_k - \sum_l a_{kl} q^{ij}_l$.

* The system is stable when $\beta_{ij} \ne 0$ for all $i \ne j$, and $\gamma_{ijk} \ne 0$ for all
  distinct $i$, $j$, $k$ such that $\beta_{ij}$ and $\beta_{ji}$ have the same sign.
* Its boundary data is the pair of sign arrays with entries $\operatorname{sign} \beta_{ij}$ at
  $(i, j)$ for $i \ne j$ and $0$ on the diagonal, and $\operatorname{sign} \gamma_{ijk}$ at
  $(i, j, k)$ for distinct $i$, $j$, $k$ with $\beta_{ij}$ and $\beta_{ji}$ of the same sign and
  $0$ elsewhere. A system $(r, A)$ is equivalent to $(r', A')$ when, for some permutation $\sigma$
  of the species, $(r', A')$ has the boundary data of the system with growth rates $r_{\sigma(i)}$
  and matrix entries $a_{\sigma(i) \sigma(j)}$.
* The system has a positive equilibrium when $A x = r$ for some $x$ with $x_i > 0$ for every $i$.

Then there are $33$ such systems, numbered $0$ to $32$, such that:

1. each of them is stable;
2. if the system numbered $k$ is equivalent to the system numbered $l$, then $k = l$;
3. every stable system is equivalent to one of them;
4. a stable system equivalent to the system numbered $k$ has a positive equilibrium exactly when
   $k \ge 18$;
5. if a stable system has no positive equilibrium, then for every curve
   $x : \mathbb R \to \mathbb R^3$ that is differentiable at every time $t \ge 0$ with derivative
   $\bigl(x_i(t) (r_i - \sum_j a_{ij} x_j(t))\bigr)_i$ and whose initial point has nonnegative
   coordinates, there is $e \in \mathbb R^3$ with $e_i (r_i - \sum_j a_{ij} e_j) = 0$ for every
   $i$ such that $x(t) \to e$ as $t \to \infty$.

Source: M. L. Zeeman, *Hopf bifurcations in competitive three-dimensional Lotka–Volterra
systems*, Dynamics and Stability of Systems 8 (1993), 189–217 (not read; unverified), credited
for the $33$ stable classes, the $18$ classes without a positive equilibrium and the convergence
in clause 5, as presented in J. Jiang and L. Niu, *On the validity of Zeeman's classification for
three dimensional competitive differential equations with linearly determined nullclines*,
J. Differential Equations 263 (2017), 7753–7781: Theorem 2.2 and Table A.1 give the $33$ stable
classes, numbered $1$ to $33$, every stable system lying in one of them up to a permutation of
the indices (§2.2), and the first paragraph of §3 states that classes $1$ to $18$ have no
positive equilibrium, every nontrivial orbit then tending to an equilibrium on the boundary of the
carrying simplex, while classes $19$ to $33$ have one. The encoding of the classes by boundary
sign data and the numbering of the representatives from $0$, with the classes without a positive
equilibrium first, are derived here. -/
theorem_wanted zeeman_stable_classes :
    let F : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun r A x i => x i * (r i - (A *ᵥ x) i)
    ∃ rep : Fin 33 → (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ,
      (∀ k, (∀ i, 0 < (rep k).1 i) ∧ (∀ i j, 0 < (rep k).2 i j) ∧
        IsZeemanStable (rep k).1 (rep k).2) ∧
      (∀ k l, ZeemanEquivalent (rep k) (rep l) → k = l) ∧
      (∀ (r : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), (∀ i, 0 < r i) →
        (∀ i j, 0 < A i j) → IsZeemanStable r A → ∃ k, ZeemanEquivalent (r, A) (rep k)) ∧
      (∀ (r : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 33), (∀ i, 0 < r i) →
        (∀ i j, 0 < A i j) → IsZeemanStable r A → ZeemanEquivalent (r, A) (rep k) →
        (HasPositiveEquilibrium r A ↔ 18 ≤ (k : ℕ))) ∧
      ∀ (r : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), (∀ i, 0 < r i) →
        (∀ i j, 0 < A i j) → IsZeemanStable r A → ¬ HasPositiveEquilibrium r A →
        ∀ x : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F r A (x t)) t) →
          x 0 ∈ Set.Ici 0 →
          ∃ e : Fin 3 → ℝ, F r A e = 0 ∧ Tendsto x atTop (𝓝 e)

/-! ## The Poincaré–Bendixson theorem for three-dimensional competitive systems -/

/-- **p-convex set.** A set $D \subseteq \mathbb R^n$ is p-convex when, for all $x, y \in D$
with $x_i \le y_i$ for every $i$, the closed segment $\{(1 - s) x + s y : 0 \le s \le 1\}$ lies
in $D$.

Source: the notion is credited to M. W. Hirsch and H. L. Smith, *Monotone dynamical systems*, in
Handbook of Differential Equations: Ordinary Differential Equations, vol. 2, Elsevier, Amsterdam,
2005, 239–357, §3.1, p. 50 of the authors' preprint of 22 November 2004, where a domain is
p-convex when it contains the segment joining any two of its points $x \le y$. -/
def IsPConvex {n : ℕ} (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≤ y → segment ℝ x y ⊆ D

/-- **Competitive system on a set.** A map $f : \mathbb R^n \to \mathbb R^n$ is competitive on a
set $D \subseteq \mathbb R^n$ when, at every $x \in D$ and for all $i \ne j$,
$\partial f_i / \partial x_j (x) \le 0$. Here $\partial f_i / \partial x_j (x)$ is the $i$-th
coordinate of the derivative of $f$ at $x$ applied to the $j$-th standard basis vector, and the
derivative of $f$ at a point where $f$ is not differentiable is taken to be $0$.

Source: the notion of a competitive system is credited to M. W. Hirsch and H. L. Smith,
*Monotone dynamical systems*, in Handbook of Differential Equations: Ordinary Differential
Equations, vol. 2, Elsevier, Amsterdam, 2005, 239–357, §3.3, p. 55 of the authors' preprint of
22 November 2004, where, for the standard cone, a vector field is competitive when
$\partial f_i / \partial x_j \le 0$ for $i \ne j$; the convention at points of
non-differentiability is derived here. -/
def IsCompetitiveOn {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ i j, i ≠ j → fderiv ℝ f x (Pi.single j 1) i ≤ 0

/-- **Poincaré–Bendixson theorem for three-dimensional competitive systems, as a statement to
prove.** Let $D \subseteq \mathbb R^3$ be open and p-convex: for all $x, y \in D$ with
$x_i \le y_i$ for every $i$, the closed segment from $x$ to $y$ lies in $D$. Let
$f : \mathbb R^3 \to \mathbb R^3$ be continuously differentiable on $D$ with
$\partial f_i / \partial x_j (x) \le 0$ for every $x \in D$ and all $i \ne j$. Let
$x : \mathbb R \to \mathbb R^3$ be differentiable at every time $t \ge 0$ with derivative
$f(x(t))$, and suppose that the closure of $\{x(t) : t \ge 0\}$ is compact and contained in $D$.
Let $\omega = \bigcap_s \overline{\{x(t) : t \ge s\}}$, the intersection over all real $s$.
Then:

1. there are no $p, q \in \omega$ with $p_i < q_i$ for every $i$;
2. if $f(p) \ne 0$ for every $p \in \omega$, then there are $T > 0$ and a curve
   $\beta : \mathbb R \to \mathbb R^3$, differentiable at every real $t$ with derivative
   $f(\beta(t))$, such that $\beta(t + T) = \beta(t)$ for every $t$ and the range of $\beta$ is
   $\omega$.

Source: M. W. Hirsch, *Systems of differential equations which are competitive or cooperative I:
limit sets*, SIAM J. Math. Anal. 13 (1982), 167–179 (not read; unverified), credited for clause
1, and M. W. Hirsch, *Systems of differential equations that are competitive or cooperative IV:
structural stability in three-dimensional systems*, SIAM J. Math. Anal. 21 (1990), 1225–1234
(not read; unverified), credited for clause 2, both as presented in M. W. Hirsch and H. L. Smith,
*Monotone dynamical systems*, in Handbook of Differential Equations: Ordinary Differential
Equations, vol. 2, Elsevier, Amsterdam, 2005, 239–357, in the authors' preprint of 22 November
2004: §3.4, Theorem 3.15, p. 57, a limit set of a competitive system contains no two points $p$,
$q$ with $p_i < q_i$ for every $i$; §3.8, Theorem 3.23, pp. 63–64, a compact limit set of a
competitive vector field in a p-convex domain of $\mathbb R^3$ that contains no equilibrium is a
periodic orbit. That section takes Theorem 3.23 from H. L. Smith, *Monotone Dynamical Systems: An
Introduction to the Theory of Competitive and Cooperative Systems*, Mathematical Surveys and
Monographs 41, American Mathematical Society, Providence, 1995, Chapter 3, section Three
Dimensional Systems, pp. 40–48 (not read; unverified). The formulation of clause 2 through a
periodic solution whose range is the omega limit set is derived here. -/
theorem_wanted competitive_poincare_bendixson_three_dim (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (D : Set (Fin 3 → ℝ)) (hD : IsOpen D) (hpc : IsPConvex D) (hf : ContDiffOn ℝ 1 f D)
    (hcomp : IsCompetitiveOn f D) (x : ℝ → Fin 3 → ℝ) (hx : ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hcpt : IsCompact (closure (x '' Set.Ici 0))) (hsub : closure (x '' Set.Ici 0) ⊆ D) :
    let ωSet := ⋂ s : ℝ, closure (x '' Set.Ici s)
    (∀ p ∈ ωSet, ∀ q ∈ ωSet, ¬ ∀ i, p i < q i) ∧
    ((∀ p ∈ ωSet, f p ≠ 0) →
      ∃ T : ℝ, 0 < T ∧ ∃ β : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt β (f (β t)) t) ∧
        (∀ t, β (t + T) = β t) ∧ Set.range β = ωSet)

/-! ## MacArthur's consumer–resource minimization principle -/

/-- **MacArthur's minimization principle, as a statement to prove.** Let $w, K \in \mathbb R^m$,
let $a = (a_{ik})$ be a real $n \times m$ array, and let $\mu, e \in \mathbb R^n$ with $e_i > 0$
for every $i$. Put
$$\alpha_{ij} = \sum_k w_k a_{ik} a_{jk}, \qquad b_i = \sum_k w_k K_k a_{ik} - \mu_i, \qquad
g_i(x) = b_i - \sum_j \alpha_{ij} x_j,$$
$$Q(x) = \sum_k w_k \Bigl(K_k - \sum_i a_{ik} x_i\Bigr)^2 + 2 \sum_i \mu_i x_i,$$
and consider the Lotka–Volterra system $\dot x_i = e_i x_i g_i(x)$. Then:

1. for every curve $x : \mathbb R \to \mathbb R^n$ and every real $t$ at which $x$ is
   differentiable with derivative $(e_i x_i(t) g_i(x(t)))_i$, the function $s \mapsto Q(x(s))$
   is differentiable at $t$ with derivative $-2 \sum_i e_i x_i(t) g_i(x(t))^2$;
2. if the matrix $\alpha$ is positive definite (symmetric with $v^{\mathsf T} \alpha v > 0$ for
   every nonzero $v \in \mathbb R^n$), there is $x^*$ with nonnegative coordinates such that
   $Q(x^*) \le Q(y)$ for every $y$ with nonnegative coordinates, every such $y$ with
   $Q(y) = Q(x^*)$ equals $x^*$, $g_i(x^*) \le 0$ and $x^*_i g_i(x^*) = 0$ for every $i$, and
   every curve $x$ that is differentiable at every time $t \ge 0$ with derivative
   $(e_i x_i(t) g_i(x(t)))_i$ and has $x_i(0) > 0$ for every $i$ satisfies $x(t) \to x^*$ as
   $t \to \infty$.

Source: R. H. MacArthur, *Species packing and competitive equilibrium for many species*, Theor.
Popul. Biol. 1 (1970), 1–11, §I, p. 1 (p. 1 read; the rest not read), credited for the principle
that equilibria of such competition equations minimize a quadratic expression, as presented in
R. Marsland III, W. Cui and P. Mehta, *The minimum environmental perturbation principle: a new
perspective on niche theory*, The American Naturalist 196 (2020), 291–305, section MacArthur's
Minimization Principle, equations (1) to (5): the consumer–resource model, MacArthur's
elimination of fast resources, the quadratic form $Q$ summed over all resources as MacArthur
did, the gradient form $\dot N_i = -e_i N_i \, \partial Q / \partial N_i$ of the consumer
dynamics, and the conditions $\partial Q / \partial N_i = 0$ for surviving and
$\partial Q / \partial N_i \ge 0$ for absent species at a stable equilibrium. Clause 1 follows
from that gradient form by the chain rule, with $Q$ normalized as above. The statement for
arbitrary real parameters, the existence and uniqueness of the minimizer for positive definite
$\alpha$, and the convergence from the open orthant in clause 2 are derived here. -/
theorem_wanted macArthur_minimization_principle {n m : ℕ} (w K : Fin m → ℝ)
    (a : Fin n → Fin m → ℝ) (μ e : Fin n → ℝ) (he : ∀ i, 0 < e i) :
    let α : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ k, w k * a i k * a j k
    let b : Fin n → ℝ := fun i => ∑ k, w k * K k * a i k - μ i
    let Q : (Fin n → ℝ) → ℝ := fun x =>
      ∑ k, w k * (K k - ∑ i, a i k * x i) ^ 2 + 2 * ∑ i, μ i * x i
    let F : (Fin n → ℝ) → Fin n → ℝ := fun x i => e i * x i * (b i - (α *ᵥ x) i)
    (∀ (x : ℝ → Fin n → ℝ) (t : ℝ), HasDerivAt x (F (x t)) t →
      HasDerivAt (fun s => Q (x s)) (-2 * ∑ i, e i * x t i * (b i - (α *ᵥ x t) i) ^ 2) t) ∧
    (α.PosDef →
      ∃ xs : Fin n → ℝ, 0 ≤ xs ∧
        (∀ y : Fin n → ℝ, 0 ≤ y → Q xs ≤ Q y) ∧
        (∀ y : Fin n → ℝ, 0 ≤ y → Q y = Q xs → y = xs) ∧
        (∀ i, b i - (α *ᵥ xs) i ≤ 0 ∧ xs i * (b i - (α *ᵥ xs) i) = 0) ∧
        ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
          (∀ i, 0 < x 0 i) → Tendsto x atTop (𝓝 xs))

/-! ## MacArthur and Wilson's island biogeography -/

/-- **MacArthur and Wilson's equilibrium number of species on an island, as a statement to
prove.** Let $P > 0$, and let $I, E : \mathbb R \to \mathbb R$ be continuous on $[0, P]$, with
$I$ strictly decreasing on $[0, P]$ and $I(P) = 0$, and $E$ strictly increasing on $[0, P]$ and
$E(0) = 0$. Then there is $S^* \in (0, P)$ such that:

1. $I(S^*) = E(S^*)$ and $I(S^*) > 0$;
2. every $S \in [0, P]$ with $I(S) = E(S)$ equals $S^*$;
3. every curve $x : \mathbb R \to \mathbb R$ that is differentiable at every time $t \ge 0$ with
   derivative $I(x(t)) - E(x(t))$ and has $x(0) \in [0, P]$ satisfies $x(t) \in [0, P]$ for
   every $t \ge 0$ and $x(t) \to S^*$ as $t \to \infty$.

Source: R. H. MacArthur and E. O. Wilson, *An equilibrium theory of insular zoogeography*,
Evolution 17 (1963), 373–387 (not read; unverified), credited for the equilibrium number of
species at which immigration and extinction balance, as presented in F. Massol, M. Dubart,
V. Calcagno, K. Cazelles, C. Jacquet, S. Kéfi and D. Gravel, *Island biogeography of food webs*,
Advances in Ecological Research 56 (2017), 183–262, §1.1, p. 185, through a master equation with
colonization rates $\lambda_S$ and extinction rates $\mu_S$ and, for linear rates, the equilibrium
of equation (3); and R. H. MacArthur and E. O. Wilson, *The Theory of Island Biogeography*,
Monographs in Population Biology 1, Princeton University Press, Princeton, 1967, Chapter 3,
Further explanations of the area-diversity pattern, pp. 19–67 (not read; unverified). Clauses 1
to 3 for general curves $I$ and $E$ and the formulation through the differential equation
$\dot S = I(S) - E(S)$ are derived here. -/
theorem_wanted macArthur_wilson_equilibrium (P : ℝ) (hP : 0 < P) (I E : ℝ → ℝ)
    (hIc : ContinuousOn I (Set.Icc 0 P)) (hEc : ContinuousOn E (Set.Icc 0 P))
    (hI : StrictAntiOn I (Set.Icc 0 P)) (hE : StrictMonoOn E (Set.Icc 0 P)) (hIP : I P = 0)
    (hE0 : E 0 = 0) :
    ∃ Sstar ∈ Set.Ioo 0 P, I Sstar = E Sstar ∧ 0 < I Sstar ∧
      (∀ S ∈ Set.Icc 0 P, I S = E S → S = Sstar) ∧
      ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (I (x t) - E (x t)) t) → x 0 ∈ Set.Icc 0 P →
        (∀ t, 0 ≤ t → x t ∈ Set.Icc 0 P) ∧ Tendsto x atTop (𝓝 Sstar)

/-- **The binomial stationary law of the linear stochastic island model, as a statement to
prove.** Let $P$ be a natural number and $\gamma, \mu > 0$. Let $Q$ be the real
$(P + 1) \times (P + 1)$ matrix with rows and columns indexed by $k, l \in \{0, \dots, P\}$ and
entries $Q_{k, k+1} = \gamma (P - k)$, $Q_{k, k-1} = \mu k$,
$Q_{k k} = -(\gamma (P - k) + \mu k)$, and $Q_{k l} = 0$ otherwise: the rate matrix of the chain
on $\{0, \dots, P\}$ that moves from $k$ to $k + 1$ at rate $\gamma (P - k)$ and to $k - 1$ at
rate $\mu k$. Let $q = \gamma / (\gamma + \mu)$ and
$\pi_k = \binom{P}{k} q^k (1 - q)^{P - k}$. For a row vector $p$, write $p Q$ for the vector
with entries $\sum_k p_k Q_{k l}$. Then:

1. a vector $p \in \mathbb R^{P + 1}$ satisfies $\sum_k p_k = 1$ and $p Q = 0$ exactly when
   $p = \pi$;
2. $\sum_k k \pi_k = P \gamma / (\gamma + \mu)$;
3. for every curve $p : \mathbb R \to \mathbb R^{P + 1}$ that is differentiable at every time
   $t \ge 0$ with derivative $p(t) Q$ and has $\sum_k p_k(0) = 1$, and every $t \ge 0$,
   $$\sum_k k\, p_k(t) = \frac{P \gamma}{\gamma + \mu} + \Bigl(\sum_k k\, p_k(0) -
   \frac{P \gamma}{\gamma + \mu}\Bigr) e^{-(\gamma + \mu) t}.$$

Source: the stochastic island model is credited to R. H. MacArthur and E. O. Wilson, *An
equilibrium theory of insular zoogeography*, Evolution 17 (1963), 373–387
(not read; unverified), as presented in F. Massol, M. Dubart, V. Calcagno, K. Cazelles,
C. Jacquet, S. Kéfi and D. Gravel, *Island biogeography of food webs*, Advances in Ecological
Research 56 (2017), 183–262, §1.1, pp. 185–188: for the master equation (1) with rates
$\lambda_S = c (T - S)$ and
$\mu_S = e S$, the mean number of species solves equation (2) and has the equilibrium (3), the
stationary law is the binomial law (11) with parameter $c / (c + e)$, and that law lies in the
kernel of the rate matrix of equation (12), whose nonzero eigenvalues are listed there. With
$T = P$, $c = \gamma$ and $e = \mu$ these give clause 2, the existence part of clause 1 and the
differential equation behind clause 3; the uniqueness in clause 1 and the explicit solution in
clause 3 are derived here. -/
theorem_wanted island_binomial_stationary_distribution (P : ℕ) (γ μ : ℝ) (hγ : 0 < γ)
    (hμ : 0 < μ) :
    let Q : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ := Matrix.of fun k l =>
      if (l : ℕ) = (k : ℕ) + 1 then γ * ((P : ℝ) - ((k : ℕ) : ℝ))
      else if (l : ℕ) + 1 = (k : ℕ) then μ * ((k : ℕ) : ℝ)
      else if l = k then -(γ * ((P : ℝ) - ((k : ℕ) : ℝ)) + μ * ((k : ℕ) : ℝ))
      else 0
    let q := γ / (γ + μ)
    let binom : Fin (P + 1) → ℝ := fun k =>
      (P.choose k : ℝ) * q ^ (k : ℕ) * (1 - q) ^ (P - (k : ℕ))
    (∀ p : Fin (P + 1) → ℝ, (∑ k, p k = 1 ∧ p ᵥ* Q = 0) ↔ p = binom) ∧
    ∑ k : Fin (P + 1), (k.1 : ℝ) * binom k = P * γ / (γ + μ) ∧
    ∀ p : ℝ → Fin (P + 1) → ℝ, (∀ t, 0 ≤ t → HasDerivAt p (p t ᵥ* Q) t) → ∑ k, p 0 k = 1 →
      ∀ t, 0 ≤ t → ∑ k : Fin (P + 1), (k.1 : ℝ) * p t k =
        P * γ / (γ + μ) +
          (∑ k : Fin (P + 1), (k.1 : ℝ) * p 0 k - P * γ / (γ + μ)) *
            Real.exp (-(γ + μ) * t)

/-! ## Hubbell's neutral theory and Etienne's sampling formula -/

/-- **Stationary law of Hubbell's local community, as a statement to prove.** Let $K$ be the
number of species, $J \ge 2$ the number of individuals, $p \in \mathbb R^K$ the relative
abundances of the metacommunity, with $p_k > 0$ for every $k$ and $\sum_k p_k = 1$, and
$m \in (0, 1)$ the immigration probability. Let $I = m (J - 1) / (1 - m)$, and let $T$ be the
set of abundance vectors $n \in \mathbb N^K$ with $\sum_k n_k = J$. For $n, n' \in \mathbb N^K$ put
$$P(n, n') = \sum_i \sum_j \frac{n_i}{J} \Bigl(\frac{(1 - m) (n - e_i)_j}{J - 1} + m p_j\Bigr)
[n' = n - e_i + e_j],$$
where $e_i$ is the $i$-th unit vector, subtraction in $\mathbb N^K$ is coordinatewise and
truncated at $0$, and $[\,\cdot\,]$ is $1$ when the condition holds and $0$ otherwise: one
individual, of species $i$ with probability $n_i / J$, dies and is replaced by an individual of
species $j$, the offspring of one of the $J - 1$ other local individuals or an immigrant. Let
$$\nu^*(n) = \frac{J!}{\prod_k n_k!} \, \frac{\Gamma(a)}{\Gamma(a + J)} \prod_k
\frac{\Gamma(I p_k + n_k)}{\Gamma(I p_k)}, \qquad a = \sum_k I p_k,$$
when $\sum_k n_k = J$, and $\nu^*(n) = 0$ otherwise, where $\Gamma$ is the Gamma function. Then:

1. $\sum_{n' \in T} P(n, n') = 1$ for every $n \in T$;
2. $\sum_{n \in T} \nu^*(n) = 1$;
3. $\sum_{n \in T} \nu^*(n) P(n, n') = \nu^*(n')$ for every $n' \in T$;
4. every $\nu : \mathbb N^K \to \mathbb R$ with $\sum_{n \in T} \nu(n) = 1$ and
   $\sum_{n \in T} \nu(n) P(n, n') = \nu(n')$ for every $n' \in T$ satisfies
   $\nu(n) = \nu^*(n)$ for every $n \in T$.

Source: S. P. Hubbell, *The Unified Neutral Theory of Biodiversity and Biogeography*, Monographs
in Population Biology 32, Princeton University Press, Princeton, 2001, Chapter 4, Local community
dynamics under ecological drift, pp. 76–112 (not read; unverified), credited for the zero-sum
local community with immigration from a metacommunity. The model and its stationary law are
presented in R. S. Etienne, D. Alonso and A. J. McKane, *The zero-sum assumption in neutral
biodiversity theory*, J. Theor. Biol. 248 (2007), 522–536, Appendix B.2, pp. 534–535: equation
(B.16) gives the one-step probabilities with which a species of abundance $N$ gains or loses an
individual in a zero-sum local community of size $J_L$ with immigration probability $m$,
equation (B.15) gives $m = I / (I + J_L - 1)$, that is $I = m (J_L - 1) / (1 - m)$, and equation
(B.22) gives the stationary law, the compound multinomial Dirichlet law with parameters $I p_k$
(so named after equation (26), p. 528). That appendix derives (B.22) species by species; the
chain on abundance vectors, clauses 1 and 2, the stationarity in clause 3 for that chain and the
uniqueness in clause 4 are derived here. -/
theorem_wanted hubbell_local_community_stationary {K J : ℕ} (hJ : 2 ≤ J) (p : Fin K → ℝ)
    (hp : ∀ k, 0 < p k) (hp1 : ∑ k, p k = 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let I := m * ((J : ℝ) - 1) / (1 - m)
    let T := Finset.Nat.antidiagonalTuple K J
    let dm : (Fin K → ℕ) → ℝ := ProbabilityTheory.dirichletMultinomialReal J (fun k => I * p k)
    let P : (Fin K → ℕ) → (Fin K → ℕ) → ℝ := fun n n' =>
      ∑ i, ∑ j, ((n i : ℝ) / J) *
        ((1 - m) * (((n - (Pi.single i 1 : Fin K → ℕ)) j : ℕ) : ℝ) / ((J : ℝ) - 1) +
          m * p j) *
        (if n' = n - (Pi.single i 1 : Fin K → ℕ) + (Pi.single j 1 : Fin K → ℕ) then 1 else 0)
    (∀ n ∈ T, ∑ n' ∈ T, P n n' = 1) ∧
    ∑ n ∈ T, dm n = 1 ∧
    (∀ n' ∈ T, ∑ n ∈ T, dm n * P n n' = dm n') ∧
    ∀ ν : (Fin K → ℕ) → ℝ, ∑ n ∈ T, ν n = 1 →
      (∀ n' ∈ T, ∑ n ∈ T, ν n * P n n' = ν n') →
      ∀ n ∈ T, ν n = dm n

open Classical in
/-- **Etienne's sampling formula for neutral biodiversity, as a statement to prove.** Let
$\theta > 0$ and $J \ge 1$, and write $x^{(k)} = x (x + 1) \cdots (x + k - 1)$ for the rising
factorial. For a set partition $\tau$ of $\{1, \dots, J\}$ with $|\tau|$ blocks and
$I \in \mathbb R$, the Ewens law with parameter $I$ gives $\tau$ the weight
$I^{|\tau|} \prod_{B \in \tau} (|B| - 1)! / I^{(J)}$. For set partitions $\tau$, $\sigma$ of
$\{1, \dots, J\}$, write $\tau \le \sigma$ when every block of $\tau$ lies in a block of $\sigma$,
and for a block $B$ of $\sigma$ let $c_B(\tau)$ be the number of blocks of $\tau$ contained in
$B$. Put
$$L_I(\sigma) = \sum_{\tau \le \sigma} \frac{I^{|\tau|} \prod_{C \in \tau} (|C| - 1)!}{I^{(J)}}
\cdot \frac{\theta^{|\sigma|} \prod_{B \in \sigma} (c_B(\tau) - 1)!}{\theta^{(|\tau|)}},$$
the law of the species partition of a sample of $J$ individuals that are grouped into ancestral
lineages by the Ewens law with parameter $I$ and whose lineages are grouped into species by the
Ewens law with parameter $\theta$. For an integer partition $D$ of $J$ with parts
$n_1, \dots, n_S$ listed in some order, and $\varphi_k$ parts equal to $k$, put
$$S_I(D) = \sum_{\sigma} L_I(\sigma)$$
over the set partitions $\sigma$ of $\{1, \dots, J\}$ whose block sizes are the parts of $D$,
$$C(D, A) = \sum_{\substack{1 \le a_i \le n_i \\ a_1 + \dots + a_S = A}} \prod_{i = 1}^S
\frac{s(n_i, a_i) (a_i - 1)!}{(n_i - 1)!},$$
where $s$ denotes the unsigned Stirling numbers of the first kind, and Etienne's formula
$$E_I(D) = \frac{J!}{\prod_i n_i \prod_{k = 1}^J \varphi_k!} \cdot \frac{\theta^S}{I^{(J)}}
\cdot \sum_{A = S}^{J} C(D, A) \frac{I^A}{\theta^{(A)}}.$$
Here a quotient with denominator $0$ is read as $0$. Then:

1. for every $I > 0$, $S_I(D) = E_I(D)$ for every integer partition $D$ of $J$, and the values
   $E_I(D)$ sum to $1$ over the integer partitions $D$ of $J$;
2. for every $D$, $E_I(D)$ tends, as $I \to \infty$, to the Ewens sampling formula
   $\frac{J!}{\theta^{(J)}} \prod_j \frac{(\theta / j)^{\varphi_j}}{\varphi_j!}$, the product
   running over the distinct parts $j$ of $D$;
3. for every $D$, $E_I(D)$ tends, as $I \to 0$ with $I > 0$, to $1$ when $D$ has the single part
   $J$ and to $0$ otherwise.

Source: R. S. Etienne, *A new sampling formula for neutral biodiversity*, Ecology Letters 8
(2005), 253–260 (not read; unverified), credited for the sampling formula and its limit as
$I \to \infty$, as presented in R. S. Etienne and H. Olff, *Confronting different models of
community structure to species-abundance data: a Bayesian model comparison*, Ecology Letters 8
(2005), 493–504, equations (8) and (9), p. 496: the formula $E_I(D)$ above with a coefficient
$K(D, A)$ in place of $C(D, A)$ and with $I = m (J - 1) / (1 - m)$, and its reduction to the
Ewens sampling formula as $m \to 1$, that is as $I \to \infty$; that work refers to Etienne (2005)
for a formula for $K(D, A)$. S. P. Hubbell, *The Unified Neutral Theory of Biodiversity and
Biogeography*, Monographs in Population Biology 32, Princeton University Press, Princeton, 2001,
Chapters 4 and 5, pp. 76–151 (not read; unverified), is credited for the neutral model, and
W. J. Ewens, *The sampling theory of selectively neutral alleles*, Theor. Popul. Biol. 3 (1972),
87–112 (not read; unverified), for the Ewens sampling formula, as presented in R. S. Etienne,
D. Alonso and A. J. McKane, *The zero-sum assumption in neutral biodiversity theory*, J. Theor.
Biol. 248 (2007), 522–536, equation (20), p. 528. The description of the sample law as a sum over
refinements of set partitions, the explicit form of $C(D, A)$ and the limit as $I \to 0$ in
clause 3 are derived here. -/
theorem_wanted etienne_sampling_formula (θ : ℝ) (hθ : 0 < θ) (J : ℕ) (hJ : 1 ≤ J) :
    let twoLevel : ℝ → Finpartition (Finset.univ : Finset (Fin J)) → ℝ := fun I σ =>
      ∑ τ : Finpartition (Finset.univ : Finset (Fin J)),
        if τ ≤ σ then
          crpProb I τ *
            (θ ^ σ.parts.card *
                (∏ B ∈ σ.parts, (((τ.parts.filter (· ⊆ B)).card - 1).factorial : ℝ)) /
              (ascPochhammer ℝ τ.parts.card).eval θ)
        else 0
    let sampleLaw : ℝ → J.Partition → ℝ := fun I D =>
      ∑ σ : Finpartition (Finset.univ : Finset (Fin J)),
        if blockSizes σ = D then twoLevel I σ else 0
    let coeff : J.Partition → ℕ → ℝ := fun D A =>
      let ab : Fin D.parts.toList.length → ℕ := fun i => D.parts.toList[i]
      ∑ a ∈ Fintype.piFinset (fun i => Finset.Icc 1 (ab i)),
        if ∑ i, a i = A then
          ∏ i, ((Nat.stirlingFirst (ab i) (a i) * (a i - 1).factorial : ℕ) : ℝ) /
            ((ab i - 1).factorial : ℝ)
        else 0
    let etienne : ℝ → J.Partition → ℝ := fun I D =>
      (J.factorial : ℝ) /
          (((D.parts.prod : ℕ) : ℝ) *
            ∏ k ∈ Finset.Icc 1 J, ((D.parts.count k).factorial : ℝ)) *
        (θ ^ D.parts.card / (ascPochhammer ℝ J).eval I) *
        ∑ A ∈ Finset.Icc D.parts.card J, coeff D A * I ^ A / (ascPochhammer ℝ A).eval θ
    (∀ I : ℝ, 0 < I →
      (∀ D : J.Partition, sampleLaw I D = etienne I D) ∧
      ∑ D : J.Partition, etienne I D = 1) ∧
    (∀ D : J.Partition, Tendsto (fun I => etienne I D) atTop (𝓝 (ewensProb θ D))) ∧
    ∀ D : J.Partition, Tendsto (fun I => etienne I D) (𝓝[>] 0)
      (𝓝 (if D.parts = {J} then 1 else 0))

/-! ## Structural stability of mutualistic networks -/

/-- **Structural stability of feasible communities, as a statement to prove.** Let $S \ge 1$ and
let $A$ be a real $S \times S$ matrix with $\det A \ne 0$ and inverse $A^{-1}$. Consider the
Lotka–Volterra system $\dot x_i = x_i (r_i - (A x)_i)$ with growth rates $r \in \mathbb R^S$, and
let $D_F(A) = \{A x : x \in \mathbb R^S, \ x_i > 0 \text{ for every } i\}$ be the feasibility
domain of $A$. Let $\Omega(A)$ be the normalized solid angle of $D_F(A)$ in Euclidean
$\mathbb R^S$: the surface measure of the set of unit vectors lying in $D_F(A)$ divided by the
surface measure of the whole unit sphere. Then:

1. for every $r \in \mathbb R^S$, $r \in D_F(A)$ exactly when $(A^{-1} r)_i > 0$ for every $i$;
2. for every $r \in \mathbb R^S$, $r \in D_F(A)$ exactly when there is $x \in \mathbb R^S$ with
   $x_i > 0$ and $x_i (r_i - (A x)_i) = 0$ for every $i$;
3. $\Omega(A) = \dfrac{|\det A|}{\pi^{S/2}} \displaystyle\int_{[0, \infty)^S}
   \exp\Bigl(-\sum_i (A x)_i^2\Bigr) \, dx$, the integral being taken with respect to Lebesgue
   measure;
4. if $d \in \mathbb R^S$ has $d_i > 0$ for every $i$ and $\operatorname{diag}(d) A +
   A^{\mathsf T} \operatorname{diag}(d)$ is positive definite (symmetric with
   $v^{\mathsf T} M v > 0$ for every nonzero $v$, where $M$ is this matrix), then for every
   $r \in D_F(A)$, every curve $x : \mathbb R \to \mathbb R^S$ that is differentiable at every
   time $t \ge 0$ with derivative $\bigl(x_i(t) (r_i - (A x(t))_i)\bigr)_i$ and has $x_i(0) > 0$
   for every $i$ satisfies $x(t) \to A^{-1} r$ as $t \to \infty$.

Source: R. P. Rohr, S. Saavedra and J. Bascompte, *On the structural stability of mutualistic
systems*, Science 345 (2014), 1253497 (not read; unverified), credited for the feasibility domain
and its normalized solid angle as a measure of structural stability, as presented in
S. Saavedra, R. P. Rohr, J. Bascompte, O. Godoy, N. J. B. Kraft and J. M. Levine, *A structural
approach for understanding multispecies coexistence*, Ecological Monographs 87 (2017), 470–486,
for $\dot N_i = N_i (r_i - \sum_j \alpha_{ij} N_j)$: the feasibility domain as the set of growth
rates with a feasible equilibrium, given by $\alpha^{-1} r > 0$ (equation (5), p. 475, for two
species; equation (10), p. 477, for $n$), and as the cone of positive combinations of the columns
of $\alpha$ (equation (12), p. 477), which give clauses 1 and 2; and in C. Song, R. P. Rohr and
S. Saavedra, *A guideline to study the feasibility domain of multi-trophic and changing
ecological communities*, J. Theor. Biol. 450 (2018), 30–36, for the opposite sign convention
$\dot N_i = N_i (r_i + \sum_j a_{ij} N_j)$: the normalized solid angle as a ratio of volumes in
the unit ball (equation (5), p. 31) and as a Gaussian integral over the positive orthant
(equation (6), p. 32), which gives clause 3 after a rescaling derived here. B. S. Goh, *Global
stability in many-species systems*, The American Naturalist 111 (1977), 135–143
(not read; unverified), is credited for clause 4, as presented in Saavedra et al. (2017),
Appendix S3: if $D \alpha + \alpha^{\mathsf T} D$ is positive definite for a positive diagonal
matrix $D$, every feasible equilibrium is globally stable. -/
theorem_wanted rohr_saavedra_bascompte_structural_stability {S : ℕ} (hS : 0 < S)
    (A : Matrix (Fin S) (Fin S) ℝ) (hA : A.det ≠ 0) :
    let F : (Fin S → ℝ) → (Fin S → ℝ) → Fin S → ℝ := fun r x i => x i * (r i - (A *ᵥ x) i)
    let DF : Set (Fin S → ℝ) := {r | ∃ x : Fin S → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = r}
    (∀ r : Fin S → ℝ, r ∈ DF ↔ ∀ i, 0 < (A⁻¹ *ᵥ r) i) ∧
    (∀ r : Fin S → ℝ, r ∈ DF ↔ ∃ x : Fin S → ℝ, (∀ i, 0 < x i) ∧ F r x = 0) ∧
    MathlibExt.solidAngle
        ((fun r => WithLp.toLp 2 r) '' DF : Set (EuclideanSpace ℝ (Fin S))) =
      |A.det| / Real.pi ^ ((S : ℝ) / 2) *
        ∫ x in Set.Ici (0 : Fin S → ℝ), Real.exp (-∑ i, (A *ᵥ x) i ^ 2) ∧
    ∀ d : Fin S → ℝ, (∀ i, 0 < d i) →
      (Matrix.diagonal d * A + Aᵀ * Matrix.diagonal d).PosDef →
      ∀ r ∈ DF, ∀ x : ℝ → Fin S → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt x (F r (x t)) t) → (∀ i, 0 < x 0 i) →
        Tendsto x atTop (𝓝 (A⁻¹ *ᵥ r))

/-! ## Discrete and spatial versus mean-field dynamics

This section states two results: the phase transition of the contact process on the lattice,
compared with the threshold of its mean-field equation, and the sign of the speed of a bistable
reaction–diffusion front. The fast-stirring limit of particle systems of Durrett and Neuhauser
(1994) and the coexistence regions of the spatial competition model of Neuhauser and Pacala
(1999) are not stated here. -/

/-- **Survival of the contact process.** Let $d$ be a natural number and $\beta \in \mathbb R$.
For a site $x \in \mathbb Z^d$ let $N(x) = \{x + e_i, x - e_i : 1 \le i \le d\}$ be the set of its
nearest neighbours, $e_i$ being the $i$-th unit vector. For a finite set $A \subseteq \mathbb Z^d$
let $\partial A$ be the set of sites outside $A$ with at least one nearest neighbour in $A$, and
put $c(A) = |A| + \beta \sum_{y \in \partial A} |N(y) \cap A|$. For a function $h$ on the finite
subsets of $\mathbb Z^d$, let $(T h)(\emptyset) = 1$ and, for $A \ne \emptyset$,
$$(T h)(A) = \frac{1}{c(A)} \Bigl(\sum_{x \in A} h(A \setminus \{x\}) + \beta \sum_{y \in
\partial A} |N(y) \cap A| \, h(A \cup \{y\})\Bigr),$$
a quotient with denominator $0$ being read as $0$. Let $u_0(B) = 1$ for $B = \emptyset$ and
$u_0(B) = 0$ otherwise, and $u_k = T^k u_0$. For $\beta > 0$, $u_k(A)$ is the probability that
the jump chain of the contact process with infection rate $\beta$ (each infected site recovers at
rate $1$, and each healthy site $y$ becomes infected at rate $\beta$ times its number of infected
nearest neighbours), started from the set $A$ of infected sites, has no infected site after at
most $k$ jumps. The process survives when there is $\varepsilon > 0$ with
$u_k(\{0\}) \le 1 - \varepsilon$ for every $k$.

Source: the contact process is credited to T. E. Harris, *Contact interactions on a lattice*,
Ann. Probab. 2 (1974), 969–988 (not read; unverified), as described in T. M. Liggett, *T. E.
Harris' contributions to interacting particle systems and percolation*, Ann. Probab. 39 (2011),
407–416, §3: an infected site recovers at rate $1$, a healthy site becomes infected at rate
$\lambda$ times its number of infected neighbours, and the process survives when, started from
finitely many infected sites, it has infected sites at all times with positive probability. The
encoding of survival through the extinction probabilities of the jump chain is derived here. -/
def ContactSurvives (d : ℕ) (β : ℝ) : Prop :=
  let nbrs : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun x =>
    Finset.univ.image fun q : Fin d × Bool => x + Pi.single q.1 (if q.2 then (1 : ℤ) else -1)
  let bdry : Finset (Fin d → ℤ) → Finset (Fin d → ℤ) := fun A => A.biUnion nbrs \ A
  let rate : Finset (Fin d → ℤ) → ℝ := fun A =>
    (A.card : ℝ) + β * ∑ y ∈ bdry A, ((nbrs y ∩ A).card : ℝ)
  let step : (Finset (Fin d → ℤ) → ℝ) → Finset (Fin d → ℤ) → ℝ := fun h A =>
    if A = ∅ then 1
    else
      (∑ x ∈ A, h (A.erase x) +
          β * ∑ y ∈ bdry A, ((nbrs y ∩ A).card : ℝ) * h (insert y A)) /
        rate A
  ∃ ε > 0, ∀ k : ℕ,
    step^[k] (fun B => if B = ∅ then 1 else 0) ({0} : Finset (Fin d → ℤ)) ≤ 1 - ε

/-- **Phase transition of the contact process and the mean-field threshold, as a statement to
prove.** Let $d \ge 1$. For a site $x \in \mathbb Z^d$ let $N(x)$ be its $2d$ nearest neighbours
$x \pm e_i$; for a finite set $A \subseteq \mathbb Z^d$ let $\partial A$ be the set of sites
outside $A$ with a nearest neighbour in $A$, and $c_\beta(A) = |A| + \beta \sum_{y \in \partial A}
|N(y) \cap A|$. For a function $h$ on the finite subsets of $\mathbb Z^d$ let
$(T_\beta h)(\emptyset) = 1$ and, for $A \ne \emptyset$,
$(T_\beta h)(A) = \bigl(\sum_{x \in A} h(A \setminus \{x\}) + \beta \sum_{y \in \partial A}
|N(y) \cap A| \, h(A \cup \{y\})\bigr) / c_\beta(A)$, a quotient by $0$ being read as $0$. The
contact process with infection rate $\beta$ survives when there is $\varepsilon > 0$ with
$(T_\beta^k u_0)(\{0\}) \le 1 - \varepsilon$ for every $k$, where $u_0$ is $1$ at the empty set
and $0$ elsewhere; for $\beta > 0$, $(T_\beta^k u_0)(\{0\})$ is the probability that the process
started from the single infected site $0$, in which infected sites recover at rate $1$ and
infect each nearest neighbour at rate $\beta$, has no infected site after at most $k$ jumps.
Then there is $\beta_c \in \mathbb R$ such that:

1. $1 / (2d - 1) \le \beta_c \le 2 / d$;
2. for every $\beta > 0$, the process survives exactly when $\beta > \beta_c$;
3. for every $\beta > 0$, every curve $u : \mathbb R \to \mathbb R$ that is differentiable at
   every time $t \ge 0$ with derivative $2 d \beta u(t) (1 - u(t)) - u(t)$ and has
   $u(0) \in (0, 1]$ satisfies $u(t) \to \max(0, 1 - 1 / (2 d \beta))$ as $t \to \infty$;
4. for every $\beta$ with $1 / (2d) < \beta \le 1 / (2d - 1)$, the process does not survive and
   $1 - 1 / (2 d \beta) > 0$.

Source: T. E. Harris, *Contact interactions on a lattice*, Ann. Probab. 2 (1974), 969–988
(not read; unverified), credited for $\beta_c < \infty$ and the lower bound
$1 / (2d - 1) \le \beta_c$, as stated in T. M. Liggett, *T. E. Harris' contributions to
interacting particle systems and percolation*, Ann. Probab. 39 (2011), 407–416, §3; R. Holley
and T. M. Liggett, *The survival of contact processes*, Ann. Probab. 6 (1978), 198–206
(not read; unverified), credited for the upper bound $\beta_c \le 2/d$, as stated in R. Durrett,
*Crabgrass, measles, and gypsy moths: an introduction to modern probability*, Bull. Amer. Math.
Soc. 18 (1988), 117–143, §4, p. 132, which refers for its proof to T. M. Liggett, *Interacting
Particle Systems*, Grundlehren der mathematischen Wissenschaften 276, Springer, New York, 1985,
Chapter VI, §1, The critical value, pp. 265–275 (not read; unverified); and C. Bezuidenhout and
G. Grimmett, *The critical contact process dies out*, Ann. Probab. 18 (1990), 1462–1482
(not read; unverified), credited for the extinction at $\beta_c$ in clause 2, as stated in
J. E. Steif and M. Warfheimer, *The critical contact process in a randomly evolving environment
dies out*, ALEA Lat. Am. J. Probab. Math. Stat. 4 (2008), 337–357, §1, Theorem 1.1, p. 338,
where the critical value is defined through the monotonicity of survival in the infection rate.
R. Durrett and S. A. Levin, *The importance of being discrete (and spatial)*, Theor. Popul.
Biol. 46 (1994), 363–394 (not read; unverified), are credited for comparing particle systems
with their mean-field equations, as presented in R. Durrett, *Stochastic spatial models*, SIAM
Rev. 41 (1999), 677–718, Example 4, equation (8), p. 682: the mean-field equation
$du/dt = -u + \beta u (1 - u)$ of the contact process in which individuals give birth at rate
$\beta$, a birth from $x$ going to $y$ with probability $p(y - x)$, a logistic equation with
carrying capacity $(\beta - 1) / \beta$; for $p$ uniform on the $2d$ nearest neighbours,
$2 d \beta$ in place of that $\beta$ gives the equation of clause 3. The convergence in
clause 3, clause 4, which follows from clauses 1 to 3, and the encoding of survival through the
extinction probabilities of the jump chain are derived here. -/
theorem_wanted contact_process_phase_transition (d : ℕ) (hd : 1 ≤ d) :
    ∃ βc : ℝ, 1 / (2 * (d : ℝ) - 1) ≤ βc ∧ βc ≤ 2 / d ∧
      (∀ β : ℝ, 0 < β → (ContactSurvives d β ↔ βc < β)) ∧
      (∀ β : ℝ, 0 < β → ∀ u : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt u (2 * d * β * u t * (1 - u t) - u t) t) →
        u 0 ∈ Set.Ioc 0 1 → Tendsto u atTop (𝓝 (max 0 (1 - 1 / (2 * d * β))))) ∧
      ∀ β : ℝ, 1 / (2 * (d : ℝ)) < β → β ≤ 1 / (2 * (d : ℝ) - 1) →
        ¬ ContactSurvives d β ∧ 0 < 1 - 1 / (2 * d * β)

/-- **The sign of the speed of a bistable front, as a statement to prove.** Let
$f : \mathbb R \to \mathbb R$ be continuously differentiable and $a \in (0, 1)$, with
$f(0) = f(1) = 0$, $f(u) < 0$ for $u \in (0, a)$, $f(u) > 0$ for $u \in (a, 1)$, $f'(0) < 0$ and
$f'(1) < 0$. A front with speed $c$ is a pair of functions $U, V : \mathbb R \to \mathbb R$,
differentiable everywhere with $U' = V$ and $V' = -c V - f(U)$ (the profile equation
$U'' + c U' + f(U) = 0$ of a travelling wave $u(t, x) = U(x - c t)$ of
$u_t = u_{xx} + f(u)$), such that $U$ is strictly decreasing, $U(\xi) \to 1$ as $\xi \to -\infty$
and $U(\xi) \to 0$ as $\xi \to \infty$. Then there is a front $(U, V)$ with some speed $c$ such
that:

1. the sign of $c$ equals the sign of $\int_0^1 f(u) \, du$, the sign of a real number being
   $-1$, $0$ or $1$;
2. every front $(\tilde U, \tilde V)$ with speed $\tilde c$ has $\tilde c = c$, and there is
   $s \in \mathbb R$ with $\tilde U(\xi) = U(\xi + s)$ for every $\xi$.

Source: D. G. Aronson and H. F. Weinberger, *Nonlinear diffusion in population genetics,
combustion, and nerve pulse propagation*, in Partial Differential Equations and Related Topics,
Lecture Notes in Mathematics, Springer, 1975, 5–49 (not read; unverified), and P. C. Fife and
J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to travelling front
solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361 (not read; unverified), are credited
for the bistable travelling front, as presented, for fronts going from $1$ at $-\infty$ to $0$
at $+\infty$, in T. Giletti, *Propagating fronts and terraces in multistable reaction-diffusion
equations*, Journées Équations aux Dérivées Partielles (2023), exposé VI: Theorem 1.3, p. VI–2,
gives a front, unique up to translation and with a single speed, for the cubic
$u (1 - u)(u - \theta)$, the existence of fronts being credited there to Aronson and
Weinberger, and Theorem 2.1, p. VI–4, proved there in the footsteps of both works, gives the same
for a reaction term whose zeros in $[0, 1]$ are finitely many and simple. The identity
$c \int U'^2 = \int_0^1 f$ behind clause 1 is presented, for a cubic $f$ and a front increasing
from $0$ to $1$, so with the opposite sign, in J. Xin, *Front propagation in heterogeneous
media*, SIAM Rev. 42 (2000), 161–230, §2.1, p. 166. Clauses 1 and 2 under the hypotheses above,
which allow a degenerate zero at $a$, are derived here. -/
theorem_wanted bistable_front_speed_sign (f : ℝ → ℝ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hneg : ∀ u ∈ Set.Ioo 0 a, f u < 0) (hpos : ∀ u ∈ Set.Ioo a 1, 0 < f u)
    (hd0 : deriv f 0 < 0) (hd1 : deriv f 1 < 0) :
    ∃ c : ℝ, ∃ U V : ℝ → ℝ,
      (∀ ξ, HasDerivAt U (V ξ) ξ) ∧ (∀ ξ, HasDerivAt V (-c * V ξ - f (U ξ)) ξ) ∧
      StrictAnti U ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      SignType.sign c = SignType.sign (∫ u in (0 : ℝ)..1, f u) ∧
      ∀ (c' : ℝ) (U' V' : ℝ → ℝ), (∀ ξ, HasDerivAt U' (V' ξ) ξ) →
        (∀ ξ, HasDerivAt V' (-c' * V' ξ - f (U' ξ)) ξ) → StrictAnti U' →
        Tendsto U' atBot (𝓝 1) → Tendsto U' atTop (𝓝 0) →
        c' = c ∧ ∃ s : ℝ, ∀ ξ, U' ξ = U (ξ + s)

end WantedExt.Biology.CompetitiveCommunityEcologyWanted
