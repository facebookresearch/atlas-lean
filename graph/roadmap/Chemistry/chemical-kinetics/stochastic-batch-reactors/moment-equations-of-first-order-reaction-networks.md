# Mean and second-moment equations of first-order reaction networks

Let $d \ge 1$ and consider a first-order reaction network on the species $S_1, \dots, S_d$: every reaction has
either no reactant or exactly one reactant molecule. Precisely, there are finitely many reactions of two
kinds.

- Inflow reactions $\emptyset \to \sum_i \zeta^0_{k,i} S_i$, indexed by $k$ in a finite set $K_0$, with
  $\zeta^0_k \in \mathbb{N}^d$ and constant propensity $\alpha^0_k \ge 0$.
- For each $l \in \{1, \dots, d\}$, reactions with the single reactant $S_l$, indexed by $k$ in a finite set
  $K_l$, with propensity $\alpha^l_k x_l$ in the state $x \in \mathbb{N}^d$, where $\alpha^l_k \ge 0$, and with
  reaction vector $\zeta^l_k \in \mathbb{Z}^d$ whose coordinates are nonnegative except the $l$-th, which is at
  least $-1$. Examples are $S_1 \to S_2$, $S_1 \to S_2 + S_3$, $S_1 \to S_1 + S_2$ and $S_1 \to \emptyset$.

Let $(Y^0_k)_{k \in K_0}$ and $(Y^l_k)_{1 \le l \le d,\ k \in K_l}$ be independent unit-rate
[Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md), and let
$X(0)$ be a random vector in $\mathbb{N}^d$ independent of them. Let $X$ be the count process of the network,
the solution of the [random time-change equations](../kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md)

$$X(t) = X(0) + \sum_{k \in K_0} Y^0_k\bigl(\alpha^0_k t\bigr)\, \zeta^0_k + \sum_{l=1}^{d} \sum_{k \in K_l} Y^l_k\Bigl(\alpha^l_k \int_0^t X_l(s)\, ds\Bigr)\, \zeta^l_k, \qquad t \ge 0;$$

it does not explode, so it is defined for all $t \ge 0$. Put

$$a = \sum_{k \in K_0} \alpha^0_k\, \zeta^0_k \in \mathbb{R}^d, \qquad B_0 = \sum_{k \in K_0} \alpha^0_k\, \zeta^0_k (\zeta^0_k)^{\mathsf T}, \qquad B_l = \sum_{k \in K_l} \alpha^l_k\, \zeta^l_k (\zeta^l_k)^{\mathsf T} \quad (1 \le l \le d),$$

and let $A$ be the real $d \times d$ matrix whose $l$-th column is $\sum_{k \in K_l} \alpha^l_k\, \zeta^l_k$.
An empty sum is zero.

1. **Means.** If $\mathbb{E}[X_i(0)] < \infty$ for every $i$, then for every $t \ge 0$ the mean $m(t) = \mathbb{E}[X(t)]$
   is finite and

    $$m(t) = m(0) + a t + \int_0^t A\, m(s)\, ds, \qquad\text{that is,}\qquad m(t) = e^{tA} m(0) + \int_0^t e^{(t-s)A} a\, ds .$$

    If $A$ is invertible, then $m(t) = e^{tA} m(0) + A^{-1}\bigl(e^{tA} - I\bigr) a$, with $I$ the identity matrix.
2. **Second moments.** If $\mathbb{E}[X_i(0)^2] < \infty$ for every $i$, then for every $t \ge 0$ the matrix
   $M(t) = \mathbb{E}\bigl[X(t) X(t)^{\mathsf T}\bigr]$ of second moments is finite and

    $$M(t) = M(0) + \int_0^t \bigl(m(s)\, a^{\mathsf T} + a\, m(s)^{\mathsf T}\bigr) ds + \int_0^t \bigl(A M(s) + M(s) A^{\mathsf T}\bigr) ds + B_0\, t + \sum_{l=1}^{d} \int_0^t m_l(s)\, B_l\, ds .$$

Both equations are linear in the moments, so the means and second moments solve a closed linear system of
ordinary differential equations. When the network has no reaction, $a = 0$, $A = 0$ and all $B$ vanish, and both
moments are constant. Example: for $\emptyset \to S_1$, $S_1 \to S_2$ and $S_2 \to 2 S_1$ with propensities
$\kappa_1$, $\kappa_2 x_1$ and $\kappa_3 x_2$,

$$a = \begin{pmatrix} \kappa_1 \\ 0 \end{pmatrix}, \qquad A = \begin{pmatrix} -\kappa_2 & 2\kappa_3 \\ \kappa_2 & -\kappa_3 \end{pmatrix}.$$

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Random time-change equations of a stochastic reaction network](../kurtz-s-law-of-large-numbers-for-reaction-networ/is-chain-path.md)

## Proof depends on

- [Non-explosion criteria and Kolmogorov equations on a countable state space](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md)
- [Compensated Poisson martingale](../../../Probability/point-processes/poisson-processes/poisson-martingales/compensated-poisson-martingale.md)
- [Duhamel's formula (variation of constants)](../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Remarks

Other pages state these related results. The
[first-moment equation of the chemical master equation](../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/cme-first-moment-equation-and-closure-discrepancy.md)
gives the mean equation for any network with affine propensities, under its own summability hypotheses, and the
[exact solution of the chemical master equation for monomolecular networks](../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/analytic-solution-of-the-cme-for-monomolecular-networks.md)
gives the whole law from a deterministic initial state when, in addition, every reaction has at most one product
molecule.

## Sources

- D. F. Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction networks*, in
  H. Koeppl, G. Setti, M. di Bernardo and D. Densmore (eds.), *Design and Analysis of Biomolecular Circuits*,
  Springer, New York (2011), pp. 3–42, <https://doi.org/10.1007/978-1-4419-6766-4_1>, authors' copy:
  <https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf>, §3.4: the stochastic equation of a
  first-order network, the mean equation (3.8) and its solution (3.9), the second-moment equation that follows
  (3.9), and the three-reaction example.
