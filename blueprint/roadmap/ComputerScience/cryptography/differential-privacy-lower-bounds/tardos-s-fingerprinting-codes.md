# Tardos's fingerprinting codes

There is an absolute constant $K$ such that, for every integer $n \ge 1$ and every $\xi \in (0, 1]$, there is an $(n, d)$-fingerprinting code with security $\xi$, as [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) defines it, of some length $d \le K n^2 \log(n/\xi)$, where $\log$ is the natural logarithm.

## Proof sketch

When $n = 1$ and $\xi > 1/2$, the code of length $0$ whose tracing accuses the one user with probability $1/2$ has security $\xi$. Otherwise $\log(n/\xi) \ge \log 2$. Take [Tardos's fingerprint code](tardos-s-fingerprint-code.md) $F_{nc\varepsilon}$ with $c = n$ and $\varepsilon = (\xi/n)^4 < 1$, of length $100 n^2 \lceil 4 \log(n/\xi) \rceil \le 100 (4 + 1/\log 2)\, n^2 \log(n/\xi)$, and let tracing return the least accused user, or $\bot$ if there is none. For a coalition $S$ and an adversary that sees only $C_S$:

- an innocent user is returned only if some user outside $S$ is accused, which, by [Tardos's code rarely accuses an innocent user](tardos-s-code-rarely-accuses-an-innocent-user.md) and a union bound over the at most $n$ users outside $S$, has probability below $n \varepsilon \le \xi$, whatever word the adversary outputs;
- on a feasible word, $\bot$ is returned only if no member of $S$ is accused. For $S = \emptyset$ no word of positive length is feasible. For $S \ne \emptyset$, the adversary followed by a fixed choice of a feasible word, the codeword of a member of $S$, when its own word is not feasible is an $S$-strategy, as a feasible word is one that satisfies the marking condition; so, by [Tardos's code accuses a member of a small coalition](tardos-s-code-accuses-a-member-of-a-small-coalit.md) with $c = n \ge \lvert S \rvert$, this has probability below $\varepsilon^{n/4} = (\xi/n)^n \le \xi$.

Tardos's generator draws its biases from a continuous distribution, while the generator of [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) draws the codebook and the key from a probability mass function. Taking the codebook itself as the key, and letting tracing average its output over the biases given the codebook, gives a code of that kind with the same probabilities in the tracing game, as the adversary sees only codewords.

## Remarks

- Tardos states the case of coalitions of size at most $c$ for $c \ge 4$ as his Corollary 3: $F_{nc(\varepsilon/n)}$ is $\varepsilon$-secure against such coalitions, with length $O(c^2 \log(n/\varepsilon))$. Here $c = n$, so every coalition is covered, and the smaller error parameter covers $n \le 3$.
- Bun, Ullman and Vadhan state an asymptotic form for a given length (their Theorem 3.2, printed for $\xi \in [0, 1]$): for every $d$ there is an $(n, d)$-fingerprinting code with security $\xi$ for $n = \tilde\Omega(\sqrt{d / \log(1/\xi)})$ users, where $\tilde\Omega$ hides polylogarithmic factors, a nearly optimal number of users for that length.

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
