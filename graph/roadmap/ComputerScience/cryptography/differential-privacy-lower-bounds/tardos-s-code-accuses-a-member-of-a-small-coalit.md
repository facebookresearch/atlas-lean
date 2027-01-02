# Tardos's code accuses a member of a small coalition

Let $n \ge c \ge 1$ be integers and $0 < \varepsilon < 1$, and let $(X, \sigma)$ be drawn from [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$. Let $C \subseteq [n]$ be a nonempty coalition with $\lvert C \rvert \le c$, and $\rho$ a $C$-strategy: a possibly randomized algorithm that sees only the rows of $X$ indexed by $C$ and outputs a word $y = \rho(X) \in \{0, 1\}^m$ satisfying the [Marking condition](../differential-privacy/marking-feasible.md), that is, $y_i = b$ whenever $X_{ji} = b$ for every $j \in C$. Then

$$
\Pr[C \cap \sigma(\rho(X)) = \emptyset] < \varepsilon^{c/4}.
$$

## Expansion

Restrict to the coalition rows without changing $c$. The score reduction and exponential moment below bound the probability of missing every member, including when $1 \le c \le 6$. Check the source for the theorem's parameters and the strategy model before formalization.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Marking condition](../differential-privacy/marking-feasible.md)

## Proof depends on

- [Reducing a missed coalition to a score bound on its rows](tardos-coalition-score-reduction.md)
- [Exponential moment of the total coalition score](tardos-coalition-exponential-moment.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI 10.1145/1346330.1346335.
