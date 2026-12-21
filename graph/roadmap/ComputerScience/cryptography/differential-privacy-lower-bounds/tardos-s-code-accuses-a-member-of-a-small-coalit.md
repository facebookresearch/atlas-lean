# Tardos's code accuses a member of a small coalition

Let $n \ge c \ge 1$ be integers and $0 < \varepsilon < 1$, and let $(X, \sigma)$ be drawn from [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$. Let $C \subseteq [n]$ be a nonempty coalition with $\lvert C \rvert \le c$, and $\rho$ a $C$-strategy: a possibly randomized algorithm that sees only the rows of $X$ indexed by $C$ and outputs a word $y = \rho(X) \in \{0, 1\}^m$ satisfying the [Marking condition](../differential-privacy/marking-feasible.md), that is, $y_i = b$ whenever $X_{ji} = b$ for every $j \in C$. Then

$$
\Pr[C \cap \sigma(\rho(X)) = \emptyset] < \varepsilon^{c/4}.
$$

## Expansion

This node states Tardos's Theorem 2 and is still to be broken down. A good expansion gives pages of their own to the results that Section 4 of his paper combines: the reduction to the coalition $C = [n]$ with $n \le c$; the pirates' total score $S = \sum_{j \in C} \sum_{i : y_i = 1} U_{ji}$ when no member of $C$ is accused; and the bound on the exponential average $\mathbb{E}[e^{-\alpha S}]$, with $\alpha = 1/(20 c)$, over all $C$-strategies (Section 4, Equations (2) and (4)). Section 4 proves the column estimate behind Equation (4) as written only for $c \ge 7$, and for $1 \le c \le 6$ only notes that the terms $R_x$ must then be computed exactly, so a good expansion also covers $1 \le c \le 6$. The folder's other Tardos pages state the weights, the score and the bound on accusing an innocent user, none of which bounds this probability.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Marking condition](../differential-privacy/marking-feasible.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335); author's copy <https://www.renyi.hu/~tardos/fingerprint.pdf>: Section 2.1, Theorem 2 (for $n \ge c \ge 1$, every coalition of size at most $c$ and every $C$-strategy, the bound $\varepsilon^{c/4}$); Section 1.2, Definition 1.1 ($C$-strategies and the marking condition); Section 4 (the proof, whose column estimate holds as written for $c \ge 7$).
