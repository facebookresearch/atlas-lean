# Collision resistance of Ajtai's hash family from worst-case SIVP

Composing Ajtai's hash collision reduction to SIS with the Micciancio–Regev worst-case reduction proves that Ajtai's lattice hash family is collision resistant under worst-case $\mathrm{SIVP}_\gamma$.

Let $n \ge 1$, let $m = m(n) = \mathrm{poly}(n)$ satisfy $m > n \log_2 q$ (so the hash family compresses), and let $q = q(n) \ge \sqrt{m n} \cdot \omega(\sqrt{\log n})$ be a prime modulus. Consider Ajtai's hash family $h_A : \{0, 1\}^m \to \mathbb{Z}_q^n$, $h_A(x) = A x \bmod q$, indexed by a uniformly random $A \in \mathbb{Z}_q^{n \times m}$. If worst-case $\mathrm{SIVP}_\gamma$ on $n$-dimensional lattices is infeasible in probabilistic polynomial time for a certain

$$
\gamma(n) = \sqrt{m} \cdot \widetilde{O}(\sqrt{n}),
$$

then the family $\{h_A\}$ is collision resistant: every probabilistic polynomial-time adversary finds distinct $x, x' \in \{0, 1\}^m$ with $h_A(x) = h_A(x')$ with probability negligible in $n$.

## Proof sketch

Any distinct $x, x' \in \{0, 1\}^m$ with $A x \equiv A x' \pmod q$ yield a nonzero vector $z = x - x' \in \{-1, 0, 1\}^m$ with $A z \equiv 0 \pmod q$ and $\|z\|_2 \le \sqrt{m}$. Thus a collision finder solves average-case $\ell_2\text{-}\mathrm{SIS}_{n, m, q, \sqrt{m}}$, which by the Ajtai–Micciancio–Regev / GPV reduction solves worst-case $\mathrm{SIVP}_\gamma$ for a certain $\gamma = \sqrt{m} \cdot \widetilde{O}(\sqrt{n})$ (GPV's form with $\beta = \sqrt{m}$).

## Depends on

- [Ajtai's hash function](../../../hash-functions-and-random-oracles/lattice-based-hashing/ajtai-hash-function.md)
- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)

## Proof depends on

- [Ajtai's hash function](../../../hash-functions-and-random-oracles/lattice-based-hashing/ajtai-hash-function.md)
- [Ajtai's hash family is collision resistant under SIS](../../../hash-functions-and-random-oracles/lattice-based-hashing/ajtai-hash-collision-resistance.md)
- [The short integer solution problem in the Euclidean norm](../../lattice-and-code-based-cryptography/lattice-problems/sis-euclidean-norm.md)
- [Ajtai–Micciancio–Regev worst-case to average-case reduction for SIS](ajtai-micciancio-regev-sis-reduction.md)

## Sources

- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", *SIAM Journal on Computing* 37(1), 2007, Corollary 5.14 ([DOI 10.1137/s0097539705447360](https://doi.org/10.1137/s0097539705447360)).
- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Proposition 5.2 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).
- M. Ajtai, "Generating hard instances of lattice problems", *STOC 1996* ([DOI 10.1145/237814.237838](https://doi.org/10.1145/237814.237838)).
