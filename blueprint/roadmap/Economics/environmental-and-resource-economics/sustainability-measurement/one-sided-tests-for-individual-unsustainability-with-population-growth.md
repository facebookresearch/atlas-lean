# One-sided tests for individual unsustainability with population growth

In the per-person economy of [green NNP per person](green-nnp-per-person-grows-at-the-interest-rate-net-of-population-growth.md), with population $N = e^{nt}$, maximum sustainable individual utility at $t$ is

$$
u^m(t) = \max\{\bar u : u(c(s)) \ge \bar u \text{ for all } s \ge t \text{ on some feasible path from } k(t)\},
$$

and the economy is *individually sustainable at $t$* if $u(c^\ast(t)) \le u^m(t)$. Write $u^\ast = u(c^\ast)$ and $\tilde H^\ast = u^\ast + \tilde\Psi\cdot\dot k^\ast + \psi_t$.

**Theorem.** Suppose $\rho - zn > 0$, the hypotheses (L) and (D) of that page hold on $[t, \infty)$, the optimal individual utility path from $t$ is unique and not constant, and $\tilde H^\ast(s)e^{-(\rho - zn)(s - t)} \to 0$ as $s \to \infty$.

1. If $Q(t)\cdot\big(i^\ast(t) - nk^\ast(t)\big) + q_t(t) \le 0$, then $u^\ast(t) > u^m(t)$.
2. If $R(t) > n$ and $\dot y(t) + \dot q_t(t) \le 0$, then $u^\ast(t) > u^m(t)$.
3. In total variables, with $I = Ni$ and $K = Nk$, the condition of part 1 is equivalent to $Q\cdot I^\ast - nQ\cdot K^\ast + Nq_t \le 0$. Also $Ny^\dagger = Y - nQ\cdot K^\ast + Nq_t$ with $Y = P\cdot C^\ast + Q\cdot I^\ast$, and when $y^\dagger(t) > 0$ the condition of part 2 is equivalent to $\frac{d}{dt}\ln\big(Y - nQ\cdot K^\ast + Nq_t\big) \le n$ at $t$.

**Proof.** *Part 1.* Write $\rho' = \rho - zn > 0$. By (L), $\dot{\tilde H}^\ast = \rho'(\tilde H^\ast - u^\ast)$. So

$$
\frac{d}{ds}[-\tilde H^\ast(s)e^{-\rho'(s - t)}] = \rho' u^\ast(s)e^{-\rho'(s - t)}.
$$

As on [one-sided tests when technology and prices change](one-sided-unsustainability-tests-when-technology-and-prices-change.md) (part 1, with $\rho'$ for $\rho$, using the [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)), the transversality condition gives $\tilde H^\ast(t) = \rho'\int_t^\infty u^\ast e^{-\rho'(s - t)}\, ds$. Uniqueness and non-constancy give $\tilde H^\ast(t) > u^m(t)$. The hypothesis gives $\tilde\Psi\cdot\dot k^\ast + \psi_t \le 0$, because $\lambda\pi > 0$ and $\dot k^\ast = i^\ast - nk^\ast$. So $u^\ast(t) \ge \tilde H^\ast(t) > u^m(t)$.

*Part 2.* By that page, $\dot y + \dot q_t = \dot y^\dagger = (R - n)(Q\cdot\dot k^\ast + q_t)$. With $R(t) > n$, the hypothesis gives $Q\cdot\dot k^\ast + q_t \le 0$ at $t$. Apply part 1.

*Part 3.* Multiplying by $N > 0$, $N\,Q\cdot(i^\ast - nk^\ast) = Q\cdot I^\ast - nQ\cdot K^\ast$. Likewise $N y^\dagger = P\cdot C^\ast + Q\cdot(I^\ast - nK^\ast) + Nq_t$. Finally, $\frac{d}{dt}\ln(Ny^\dagger) = n + \dot y^\dagger/y^\dagger$, which is at most $n$ exactly when $\dot y^\dagger \le 0$, given $y^\dagger > 0$.

Parts 1 and 2 are the source's Proposition 8, equation (50). The source's extra assumption (uniqueness, non-constant individual utility and $R > n$) covers both tests; part 1 here does not need $R > n$, and part 2 keeps it. Part 3 gives its total-unit forms (52)–(53). The source's statement (51) of the individual value of time is the analogue of [the value of time](the-value-of-time-is-the-discounted-stream-of-exogenous-growth-in-green-nnp.md) with $R - n$ in place of $R$.

## Depends on

- [Green NNP per person grows at the interest rate net of population growth times augmented net investment per person](green-nnp-per-person-grows-at-the-interest-rate-net-of-population-growth.md)
- [One-sided unsustainability tests when technology and prices change over time](one-sided-unsustainability-tests-when-technology-and-prices-change.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 4, definitions (30)–(31), Proposition 8 (equation (50)), the individual value of time (51), and the total-unit forms (52)–(53), printed pp. 624–627.
