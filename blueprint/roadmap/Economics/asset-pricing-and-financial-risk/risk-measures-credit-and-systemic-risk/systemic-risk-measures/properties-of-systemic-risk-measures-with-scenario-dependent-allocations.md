# Properties of systemic risk measures with scenario-dependent allocations

Consider the [systemic risk measure with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md) $\rho$ at the level $B$, under that page's standing assumptions: utilities $u_n$ that are increasing, strictly concave and differentiable with the Inada conditions and $u_n(x)/x \to \infty$ as $x \to -\infty$, the Orlicz heart $M^\Phi$, admissible allocations $\mathcal{C} = \mathcal{C}_0 \cap M^\Phi$ forming a convex cone with $\mathbb{R}^N \subseteq \mathcal{C} \subseteq \mathcal{C}_{\mathbb{R}}$, a level $B$ attained by some deterministic allocation, and the integrability condition on the conjugates $v_n$.

**Theorem.**

1. $\rho$ is finite-valued, monotone decreasing, convex, continuous and subdifferentiable on $M^\Phi$, and the infimum may equivalently be taken over allocations with $E[\sum_n u_n(X_n + Y_n)] = B$. An optimal allocation in $\mathcal{C}_0 \cap M^\Phi$, if it exists, is unique.
2. For every $X \in M^\Phi$,

    $$
    \rho(X) = \max_{Q \in \mathcal{D}} \Big( \sum_{n=1}^N E_{Q_n}[-X_n] - \alpha_B(Q) \Big), \qquad \alpha_B(Q) = \sup\Big\{ \sum_{n} E_{Q_n}[-Z_n] : Z \in M^\Phi,\ \sum_n E[u_n(Z_n)] \ge B \Big\},
    $$

    where $\mathcal{D}$ consists of the vectors $Q = (Q_1, \dots, Q_N)$ of probability measures with $Q_n \ll P$, $dQ_n/dP \in L^{\varphi_n^*}$ $= \{ Z : E[\varphi_n^*(cZ)] < \infty \text{ for some } c > 0 \}$, the Orlicz space of the convex conjugate $\varphi_n^*(y) = \sup_x (xy - \varphi_n(x))$ (the dual space of $M^{\varphi_n}$), and $\alpha_B(Q) < \infty$, such that $\sum_n (E_{Q_n}[Y_n] - Y_n) \le 0$ for all $Y \in \mathcal{C}_0 \cap M^\Phi$. If $\pm(e_i \mathbf{1}_A - e_j \mathbf{1}_A) \in \mathcal{C}$ for all $A \in \mathcal{F}$, then every $Q \in \mathcal{D}$ has $Q_i = Q_j$.

3. For $A \in \mathbb{R}$, with

    $$
    \pi_A(X) = \sup\{ E[\sum_n u_n(X_n + Y_n)] : Y \in \mathcal{C},\ \sum_n Y_n \le A \} ,
    $$

    one has $B = \pi_A(X)$ if and only if $A = \rho(X)$, where $\rho = \rho_B$ is the systemic risk measure at the level $B$.

## Depends on

- [Systemic risk measures with scenario-dependent allocations](systemic-risk-measures-with-scenario-dependent-allocations.md): the measure $\rho$, the allocations and the standing assumptions.

## Proof depends on

- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): for the concave function $\Lambda = \sum_n u_n$ (Jensen's inequality applied to $-\Lambda$), the bound $B \le E[\Lambda(X + Y_m)] \le \Lambda(E[X + Y_m])$ used to show $\rho(X) > -\infty$ (Appendix A.1, (A.1)). Integrability of $\Lambda(X + Y_m)$ comes first: each $u_n$ is bounded above by an affine function (Lemma A.1(a)) and $X + Y_m$ is integrable, so the positive part $\Lambda(X + Y_m)^+$ is integrable; hence $E[\Lambda(X + Y_m)]$ is defined in $[-\infty, \infty)$, and $E[\Lambda(X + Y_m)] \ge B$ makes the negative part integrable too. Jensen's inequality is applied only after that.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): applied to the non-negative non-decreasing increments $\Lambda(X + k \mathbf{1}) - \Lambda(X)$ along the integers $k \to \infty$, with the integrable baseline $\Lambda(X)$ for $X \in M^\Phi$; this gives $E[\Lambda(X + k \mathbf{1})] \uparrow \Lambda(+\infty)$, a limit that may be infinite and is not claimed integrable, and monotonicity in $m$ gives the same limit over real $m \to \infty$ (proof of Proposition 2.4, used to show $\rho(X) < +\infty$).
- [Fenchel–Moreau theorem](../../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-moreau.md): the convex conjugate and the Fenchel inequality used for the penalty.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Biagini–Frittelli extension of the Namioka–Klee theorem: a convex monotone function on a Fréchet lattice is continuous and subdifferentiable on the interior of its domain, with a maximum representation over positive functionals (BFFM20 Theorem A.2).
- Frittelli–Scandolo (2006), Propositions 3.9 and 3.11, used for the dual representation of part 2.
- Duality between the Orlicz heart $M^\Phi$ and the Orlicz space $L^{\Phi^*}$.

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Section 2 ((2.3), Assumption 2.2 and Proposition 2.4), Section 3 (Proposition 3.1 with (3.1)–(3.3) and item (i)) and Section 4.1 (Proposition 4.1(a)).
