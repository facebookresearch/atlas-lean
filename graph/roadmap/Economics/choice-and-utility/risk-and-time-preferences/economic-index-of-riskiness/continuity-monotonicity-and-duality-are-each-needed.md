# Continuity, monotonicity and duality are each needed to characterize riskiness up to order

*Setting.* Gambles, agents, acceptance, $i \rhd j$, indices, duality and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md); first-order dominance, first-order monotonicity, continuity and ordinal equivalence are as on [the ordinal characterization page](riskiness-is-ordinally-characterized-by-continuity-monotonicity-and-duality.md), which shows that the three properties together force ordinal equivalence to $R$.

**Proposition.** Each of the three hypotheses is needed:

1. $Q_1 = \varphi \circ R$, with $\varphi(t) = t$ for $0 < t \le 1$, $\varphi(t) = 1$ for $1 \le t \le 2$ and $\varphi(t) = t - 1$ for $t \ge 2$, is continuous and satisfies duality, but is not first-order monotonic and not ordinally equivalent to $R$.
2. Let $A$ be a nonempty proper subset of the gambles of riskiness $1$, and put $Q_2(g) = R(g)$ if $R(g) < 1$ or $g \in A$, and $Q_2(g) = R(g) + 1$ otherwise. Then $Q_2$ is first-order monotonic and satisfies duality, but is not continuous and not ordinally equivalent to $R$.
3. Sarin's index $S(g) = \mathbb E[e^{-g}]$ is continuous and first-order monotonic, but violates duality, and is not ordinally equivalent to $R$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Continuity, monotonicity and duality characterize riskiness up to order](riskiness-is-ordinally-characterized-by-continuity-monotonicity-and-duality.md)

## Proof depends on

- [Riskiness is continuous](riskiness-is-continuous.md)
- [Riskiness respects first- and second-order stochastic dominance](riskiness-respects-stochastic-dominance.md)
- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)


## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section VI, statement (6.1), p. 822; proof in Section X.N, pp. 834–835 (the collapsed and torn indices); Sarin's index and the numerical example in Section VIII.E, p. 826.
