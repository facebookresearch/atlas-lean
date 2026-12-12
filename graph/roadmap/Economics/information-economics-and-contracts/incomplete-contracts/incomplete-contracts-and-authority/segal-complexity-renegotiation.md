# Segal complexity and renegotiation

When there are many potential trades that are indistinguishable ex ante and parties cannot commit not to renegotiate, the best contract does asymptotically no better than having no contract at all, which gives a foundation for incomplete contracts.

**Setting.** Use the [hold-up model](holdup-investment-renegotiation-model.md) with a seller's investment and $N$ potential widgets. Ex ante the widgets are symmetric: the joint distribution of their values and costs is invariant under permutations of their labels; ex post one widget is the efficient trade and the rest are unprofitable variants. Renegotiation is always efficient and splits surplus by fixed shares. Let $W_N^*$ be the supremum, over all contracts and message mechanisms, of expected total surplus net of investment cost, and $W_N^0$ that of the null contract.

**Theorem (Segal 1999).** Under Segal's conditions on the random environment,

$$
\lim_{N\to\infty}\big(W_N^*-W_N^0\big)=0.
$$

## Expansion

- Reduce to renegotiation-proof mechanisms whose ex post payoffs depend only on the efficient widget's characteristics.
- Use ex ante symmetry to show any contract's default trade hits the efficient widget with probability of order $1/N$.
- Bound the incentive effect of any contract by this vanishing probability and conclude.

## Depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)

## Proof depends on

- [Hold-up model with specific investment and renegotiation](holdup-investment-renegotiation-model.md)
- [Hart–Moore incomplete contracts and renegotiation](hart-moore-incomplete-renegotiation.md)

## Sources

- [Segal (1999), Complexity and Renegotiation: A Foundation for Incomplete Contracts, Review of Economic Studies 66, 57–82](https://doi.org/10.1111/1467-937x.00078)
