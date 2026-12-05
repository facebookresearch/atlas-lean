# Threshold cutoff characterization of exit and entry policies

When private scrap values and entry costs have continuous bounded-support distributions, optimal incumbent exit and potential-entrant entry strategies take unique threshold cutoff forms, yielding continuous entry and exit probabilities in the continuation value.

Consider the [incumbent and entrant Bellman equations](incumbent-and-entrant-bellman-equations.md) in an Ericson–Pakes industry where scrap values $\phi$ and entry costs $\kappa$ are drawn independently across firms and periods from continuous cumulative distribution functions $F_\phi$ and $F_\kappa$ with bounded supports. Define the incumbent continuation value and expected entry value:

$$
W(\omega, s_{-i}) = \max_{x \in [0, \bar{x}]} \Bigl(-c(x) + \beta \mathbb{E}\bigl[\bar{V}(\omega', s'_{-i}) \mid \omega, s_{-i}, x, \sigma_{-i}\bigr]\Bigr),
$$

$$
W^e(s) = \beta \mathbb{E}\bigl[\bar{V}(\omega^e, s'_{-e}) \mid s, \sigma_{-e}\bigr].
$$

**Lemma (Doraszelski–Satterthwaite 2010, Section 2).**

1. An incumbent remains active with probability $p^{\mathrm{stay}}(\omega, s_{-i}) = F_\phi(W(\omega, s_{-i}))$ (exiting iff $\phi > W(\omega, s_{-i})$), which is continuous and nondecreasing in $W(\omega, s_{-i})$.
2. A potential entrant enters with probability $p^{\mathrm{ent}}(s) = F_\kappa(W^e(s))$ (entering iff $\kappa \le W^e(s)$), which is continuous and nondecreasing in $W^e(s)$.
3. The ex-ante value function satisfies

    $$
    \bar{V}(\omega, s_{-i}) = \pi(\omega, s) + \mathbb{E}_\phi\bigl[\max\bigl(\phi, W(\omega, s_{-i})\bigr)\bigr],
    $$

    which is continuous and convex in $W(\omega, s_{-i})$.

**Proof sketch.** Comparing $\phi$ against $W$ directly gives the cutoff rule; because $F_\phi$ has no atoms, ties $\phi = W$ occur with probability zero, making $W \mapsto F_\phi(W)$ and $W \mapsto \int \max(\phi, W)\, dF_\phi(\phi)$ continuous (and convex as a pointwise expectation of affine maxima). The entry claim is identical.

## Depends on

- [Incumbent and entrant Bellman equations in dynamic oligopoly](incumbent-and-entrant-bellman-equations.md)

## Proof depends on

- [Incumbent and entrant Bellman equations in dynamic oligopoly](incumbent-and-entrant-bellman-equations.md)

## Sources

- Ulrich Doraszelski and Mark Satterthwaite, "Computable Markov-perfect industry dynamics", *The RAND Journal of Economics* 41(2):215–243, 2010, [doi:10.1111/j.1756-2171.2010.00097.x](https://doi.org/10.1111/j.1756-2171.2010.00097.x), Section 2 (pp. 222–223).
