# Augmented net investment of a resource exporter facing changing export prices

Consider the economy of the source's Proposition 7 (after Vincent, Panayotou and Hartwick). It owns foreign capital $K(t)$ earning a constant world real interest rate $R > 0$ and a non-renewable resource stock $S(t)$ depleted at rate $V(t)$, so $\dot S = -V$. Depletion is exported at an exogenous world price $Q_V(t)$, with differentiable extraction cost $X(V)$, and

$$
\dot K = RK + Q_V(t)V - C - X(V).
$$

Utility is $U(C)$ for a single consumption good, which is the numeraire. The current-value Hamiltonian is

$$
H = U(C) + \Psi_K\big[RK + Q_V(t)V - C - X(V)\big] - \Psi_S V.
$$

Real investment prices are $Q_K = \Psi_K/(\lambda\pi)$ and $Q_S = \Psi_S/(\lambda\pi)$. Since consumption is the numeraire, $\lambda\pi = \Psi_K$ (equivalently $P = 1$), so $Q_K = 1$. Augmented net investment, as on [one-sided tests when technology and prices change](one-sided-unsustainability-tests-when-technology-and-prices-change.md), is

$$
Q^\dagger\cdot I^\dagger = Q_K\dot K + Q_S\dot S + Q_t = \dot K - Q_S V + Q_t.
$$

**Theorem.** Suppose that along the path $\Psi_K > 0$, $\partial H/\partial V = 0$ and $\lambda\pi = \Psi_K$. Suppose also that the value of time satisfies the hypotheses of [the value of time](the-value-of-time-is-the-discounted-stream-of-exogenous-growth-in-green-nnp.md) with constant $R$, and that the time-alone derivative of green NNP is $Y_t(s) = \dot Q_V(s)V(s)$. Then, at every $t$,

$$
Q_S = Q_V(t) - X'(V), \qquad Q^\dagger\cdot I^\dagger = \dot K - \big[Q_V(t) - X'(V)\big]V + \int_t^\infty \dot Q_V(s)V(s)e^{-R(s - t)}\, ds.
$$

**Proof.** $\partial H/\partial V = \Psi_K\big(Q_V(t) - X'(V)\big) - \Psi_S = 0$, so $Q_S = \Psi_S/\Psi_K = Q_V(t) - X'(V)$. The value-of-time page with constant $R$ gives $Q_t(t) = \int_t^\infty \dot Q_V(s)V(s)e^{-R(s - t)}\, ds$. Substitute both into $\dot K - Q_S V + Q_t$.

This is the source's Proposition 7, equation (28). The source obtains $Y_t = \dot Q_V V$ from green NNP $Y = C + \dot K + Q_S\dot S = RK + Q_V(t)V - X(V) - Q_S V$, differentiating with respect to time alone at fixed stocks and prices. Here that derivative is taken as the stated hypothesis. Combined with the augmented Hartwick rule (part 4 of the augmented-tests page), (28) gives the main result of Vincent et al., as the source notes.

## Depends on

- [One-sided unsustainability tests when technology and prices change over time](one-sided-unsustainability-tests-when-technology-and-prices-change.md)
- [The value of time is the discounted stream of exogenous growth in green NNP](the-value-of-time-is-the-discounted-stream-of-exogenous-growth-in-green-nnp.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 3, Proposition 7 (equation (28)) and its proof, printed p. 623.
