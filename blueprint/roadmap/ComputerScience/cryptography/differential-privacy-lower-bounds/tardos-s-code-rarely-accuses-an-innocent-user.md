# Tardos's code rarely accuses an innocent user

Let $n \ge c \ge 1$ be integers and $0 < \varepsilon < 1$, and let $(X, \sigma)$ be drawn from [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$. Let $j \in [n]$ be a user, $C \subseteq [n] \setminus \{j\}$ a coalition that does not contain $j$, of any size and possibly empty, and $\rho$ a possibly randomized algorithm that sees only the rows of $X$ indexed by $C$ and outputs a word $\rho(X) \in \{0, 1\}^m$, whether or not that word satisfies the marking condition. Then

$$
\Pr[j \in \sigma(\rho(X))] < \varepsilon.
$$

## Proof sketch

As in Tardos's proof, draw the biases, the rows of $X$ indexed by $C$ and the word $y = \rho(X)$ before row $j$, which, given the biases, is independent of them. For fixed biases and a fixed word, [Tardos soundness fixed bias](../differential-privacy/tardos-soundness-fixed-bias.md), with $k = \lceil \log(1/\varepsilon) \rceil$ and every bias at least $1/(300 c)$, bounds the probability that the rule accuses user $j$ by $\varepsilon$. Averaging over the biases and $y$ gives the bound.

## Remarks

- Tardos states this as his Theorem 1 for $C$-strategies, which his Definition 1.1 gives for nonempty coalitions and asks to satisfy the marking condition. He notes (Section 2.2) that the proof does not use the marking condition, and the proof (Section 3) fixes $\rho(X)$ before row $j$ is drawn, which applies as it stands to an algorithm that sees no row.
- The bound is for one fixed innocent user; a union bound over the innocent users bounds the probability of accusing any of them.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)

## Proof depends on

- [Tardos soundness fixed bias](../differential-privacy/tardos-soundness-fixed-bias.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335); author's copy <https://www.renyi.hu/~tardos/fingerprint.pdf>: Section 2.1, Theorem 1 (for $n \ge c \ge 1$, every user $j$, every coalition not containing $j$ and every $C$-strategy, the bound $\varepsilon$); Section 2.2 (the proof does not use the marking condition); Section 3 (the proof).
