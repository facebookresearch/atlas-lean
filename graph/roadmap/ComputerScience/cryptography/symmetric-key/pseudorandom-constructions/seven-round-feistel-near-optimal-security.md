# Seven-round Luby–Rackoff permutations are secure up to nearly $2^n$ queries

Patarin proved that the seven-round Luby–Rackoff construction is a secure pseudorandom permutation against adversaries making almost $2^n$ queries on $2n$-bit blocks, far beyond the $2^{n/2}$ birthday bound.

**Theorem (Patarin, 2003).** Let $\Psi^7(f_1, \dots, f_7)$ be the $7$-round Feistel permutation on $\{0,1\}^{2n}$ with round functions $f_1, \dots, f_7 : \{0,1\}^n \to \{0,1\}^n$ chosen independently and uniformly at random. For every fixed $\varepsilon > 0$, the maximum advantage with which an adaptive chosen-plaintext adversary making at most $q \le 2^{n(1-\varepsilon)}$ queries distinguishes $\Psi^7$ from a uniformly random permutation of $\{0,1\}^{2n}$ tends to $0$ as $n \to \infty$ (the maximum being over all, computationally unbounded, such adversaries). Thus $\Psi^7$ is a pseudorandom permutation up to $2^{n(1-\varepsilon)}$ queries, whereas three or four rounds are secure only up to about $2^{n/2}$ queries.

## Expansion

The proof uses Patarin's coefficient-H technique: for any $q$ fixed distinct inputs and outputs, the number of $7$-tuples of round functions mapping the inputs to the outputs is at least $(1 - \varepsilon_n)$ times its expected value $\lvert \{0,1\}^{n} \rvert^{\,7 \cdot 2^n} / 2^{2nq}$, where $\varepsilon_n \to 0$. This is established by counting solutions of systems of equations in the intermediate values (the "mirror theory" of $\ne$-systems) and showing that degenerate equalities among internal values are rare when $q \le 2^{n(1-\varepsilon)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Feistel networks and the Luby–Rackoff theorem.
- Patarin's coefficient-H technique for bounding distinguishing advantage.
- Counting solutions of systems of non-equality equations over $\{0,1\}^n$.

## Depends on

- [Luby–Rackoff theorem](lubyrackoff-theorem.md)

## Proof depends on

- [Luby–Rackoff theorem](lubyrackoff-theorem.md)

## Sources

- J. Patarin, "Luby–Rackoff: 7 rounds are enough for $2^{n(1-\varepsilon)}$ security", Advances in Cryptology – CRYPTO 2003, LNCS 2729, 513–529, [https://doi.org/10.1007/978-3-540-45146-4_30](https://doi.org/10.1007/978-3-540-45146-4_30) (main theorem on 7-round Feistel security).
