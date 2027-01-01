# Reducing a missed coalition to a score bound on its rows

Let $n\ge c\ge1$ be integers, $0<\varepsilon<1$, $k=\lceil\log(1/\varepsilon)\rceil$ and $Z=20ck$. Fix $C\subseteq[n]$ of size $1\le s\le c$. A randomized rule $\rho$ sees just the rows indexed by $C$ in [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$, uses independent coins and returns a word satisfying the [marking condition](../differential-privacy/marking-feasible.md) for $C$.

In a second experiment draw $F_{sc\varepsilon}$, label its $s$ rows by $C$ in increasing order, and apply the same rule to those rows. Let $S$ be the sum of their [Tardos scores](../differential-privacy/tardos-score.md) on the returned word. Then

$$
\Pr_{F_{nc\varepsilon},\rho}\!\left[C\cap\sigma(\rho(X))=\varnothing\right]
\le \Pr_{F_{sc\varepsilon},\rho}[S\le sZ].
$$

Here $\sigma$ accuses at scores strictly above $Z$, so equality with $Z$ does not count as an accusation.

## Expansion

Identify the joint law of the retained rows and the biases in the two experiments. Separate this restriction of the code from the deterministic sum of the individual score bounds. Check the source for the code and marking conventions before formalization.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Marking condition](../differential-privacy/marking-feasible.md)
- [Tardos score](../differential-privacy/tardos-score.md)
- [Tardos accusation](../differential-privacy/tardos-accuses.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI 10.1145/1346330.1346335. The bound here is derived from the definitions on the linked pages.
