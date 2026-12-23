# Fingerprinting codes of length $O(n^2 \log(n/\xi))$

There is an absolute constant $K$ such that, for every integer $n \ge 1$ and every $\xi \in (0, 1]$, there is an $(n, d)$-fingerprinting code with security $\xi$, as [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) defines it, of some length $d \le K n^2 \log(n/\xi)$, where $\log$ is the natural logarithm.

## Remarks

The source's claims beyond the statement above.

- Tardos states the case of coalitions of size at most $c$ for $c \ge 4$ as his Corollary 3: $F_{nc(\varepsilon/n)}$ is $\varepsilon$-secure against such coalitions, with length $O(c^2 \log(n/\varepsilon))$.
- Bun, Ullman and Vadhan state an asymptotic form for a given length (their Theorem 3.2, printed for $\xi \in [0, 1]$): for every $d$ there is an $(n, d)$-fingerprinting code with security $\xi$ for $n = \tilde\Omega(\sqrt{d / \log(1/\xi)})$ users, where $\tilde\Omega$ hides polylogarithmic factors, a nearly optimal number of users for that length.

[Tardos codes: optimal fully collusion-resilient fingerprinting](../privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/tardos-fingerprinting-code.md) states Tardos's corollary in his own form, for $c \ge 4$, with his converse.

## Depends on

- [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md)

## Proof depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Tardos's code rarely accuses an innocent user](tardos-s-code-rarely-accuses-an-innocent-user.md)
- [Tardos's code accuses a member of a small coalition](tardos-s-code-accuses-a-member-of-a-small-coalit.md)
- [Feasible words are those that satisfy the marking condition](../differential-privacy/feasible-iff-marking-feasible.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335); author's copy <https://www.renyi.hu/~tardos/fingerprint.pdf>: Section 1.2, Definition 1.1 (fingerprint codes, $C$-strategies and the marking condition); Section 2.1 (the code $F_{nc\varepsilon}$, Theorems 1 and 2); Section 2.2, Corollary 3 (the code $F_{nc(\varepsilon/n)}$ is $\varepsilon$-secure against coalitions of size $c$ for $c \ge 4$, with length $O(c^2 \log(n/\varepsilon))$).
- M. Bun, J. Ullman and S. Vadhan, "Fingerprinting codes and the price of approximate differential privacy", *SIAM Journal on Computing* 47(5):1888–1938, 2018, <https://arxiv.org/abs/1311.3158> (version 3): Section 3.1, Definition 3.1 (codes with security $\xi$) and Theorem 3.2 (an asymptotic form of the result, credited to Tardos, for codes of a given length).
