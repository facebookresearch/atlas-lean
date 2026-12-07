# Unique autarky equilibrium with two quality levels

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), let there be two quality levels, $Q = \{L, H\}$ with $0 < L < H$, and let firms price at the common mark-ups of the source, $p_q = c_q + \theta_q/q$. Write

$$\phi_q(y) = e^{(y - c_q)q - \theta_q}, \qquad x_q = \frac{f_qq}{\theta_q} \quad (q \in Q)$$

for the income effect on demand and the break-even sales of a variety of quality $q$, with $f_q > 0$ and $\theta_q \in (0, 1)$, and let $\mathbb E$ be the expectation over the income distribution $G$. An *autarky equilibrium with both segments active* is a pair $(n_L, n_H)$ with $n_L, n_H > 0$ solving the market-clearing conditions

$$x_q = N\,\mathbb E\Bigl[\frac{n_q^{\theta_q - 1}\phi_q(y)}{n_L^{\theta_L}\phi_L(y) + n_H^{\theta_H}\phi_H(y)}\Bigr] \qquad (q = L, H).$$

**Theorem.** There is exactly one autarky equilibrium with both segments active.


## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II.B (the common mark-ups (6), demand (7) and profits (8)), Section III (break-even sales (9), aggregate demand (10), market clearing (11) and the argument that every segment is active) and Proposition 1, with its proof in Appendix A ((A1)–(A2), the curves LL and HH, and the determinant (A3), positive because $r_L$ and $r_H$ are negatively correlated and the $\theta_q$ are below one). The page gives the existence and uniqueness argument along the aggregate-demand line $n_Lx_L + n_Hx_H = N$, where the source's determinant bound becomes the variance bound above. Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
- Not stated here: the source's argument (Section III, p. 732, from demand (7)) that in an autarky equilibrium every quality segment is active. The theorem above is restricted to equilibria in which both segments are active, so it covers Proposition 1 only in part.
