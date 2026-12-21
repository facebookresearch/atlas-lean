# Tardos's code rarely accuses an innocent user

Let $n \ge c \ge 1$ be integers and $0 < \varepsilon < 1$, and let $(X, \sigma)$ be drawn from [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$. Let $j \in [n]$ be a user, $C \subseteq [n] \setminus \{j\}$ a coalition that does not contain $j$, of any size and possibly empty, and $\rho$ a possibly randomized algorithm that sees only the rows of $X$ indexed by $C$ and outputs a word $\rho(X) \in \{0, 1\}^m$, whether or not that word satisfies the marking condition. Then

$$
\Pr[j \in \sigma(\rho(X))] < \varepsilon.
$$

## Remarks

The source's claims beyond the statement above. Tardos states this as his Theorem 1 for $C$-strategies, which his Definition 1.1 gives for nonempty coalitions and asks to satisfy the marking condition. He notes (Section 2.2) that the proof does not use the marking condition.

The statement above extends Theorem 1 to the empty coalition. The bound is for one fixed innocent user.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)

## Proof depends on

- [Tardos soundness fixed bias](../differential-privacy/tardos-soundness-fixed-bias.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335); author's copy <https://www.renyi.hu/~tardos/fingerprint.pdf>: Section 2.1, Theorem 1 (for $n \ge c \ge 1$, every user $j$, every coalition not containing $j$ and every $C$-strategy, the bound $\varepsilon$); Section 2.2 (the proof does not use the marking condition); Section 3 (the proof).
