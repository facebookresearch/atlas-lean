# Continuity, monotonicity and duality characterize riskiness up to order

*Setting.* Gambles, agents, acceptance, the relation $i \rhd j$ (uniformly more risk-averse), indices and the duality axiom are as on [the riskiness index page](riskiness-index-duality-characterization.md); $R$ is the riskiness. Gambles are taken as random variables on a common probability space. For gambles $g, g^*$, $g$ *first-order dominates* $g^*$ if some gamble distributed like $g$ is $\ge g^*$ surely and $> g^*$ with positive probability. An index $Q$ is

- *first-order monotonic* if $Q(g) < Q(g^*)$ whenever $g$ first-order dominates $g^*$;
- *continuous* if $Q(g_n) \to Q(g)$ whenever the gambles $g_n$ are uniformly bounded and converge to the gamble $g$ in probability.

$Q$ is *ordinally equivalent* to $R$ if $Q(g) > Q(h) \iff R(g) > R(h)$ for all gambles $g, h$.

**Theorem.** Every continuous, first-order monotonic index that satisfies duality is ordinally equivalent to $R$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)
- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.C (first-order dominance and first-order monotonicity, p. 818), Section V.D (continuity, with convergence in probability of uniformly bounded gambles), Section VI, Theorem D (p. 822); proof in Section X.M (p. 834), which refers to the proof of (12) in Section X.D (pp. 831–832). As in the source, $Q$ is applied to gambles as random variables.
