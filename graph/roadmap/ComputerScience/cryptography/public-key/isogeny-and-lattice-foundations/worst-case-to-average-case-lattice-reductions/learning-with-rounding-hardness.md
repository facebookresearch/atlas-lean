# Learning with rounding and lattice-based pseudorandom functions

Banerjee, Peikert and Rosen introduced learning with rounding, a deterministic variant of learning with errors, and proved it as hard as LWE when the modulus is superpolynomially larger than the rounding modulus times the error bound.

**Theorem (Banerjee–Peikert–Rosen, 2012).** Let $n \ge 1$ and $q \ge p \ge 2$ be integers, and for $x \in \mathbb{Z}_q$ define the rounding $\lfloor x \rceil_p = \lfloor (p/q) \cdot \bar x \rceil \bmod p \in \mathbb{Z}_p$, where $\bar x \in \{0, \dots, q-1\}$ represents $x$ and $\lfloor \cdot \rceil$ rounds to the nearest integer. For $s \in \mathbb{Z}_q^n$ the LWR distribution $L_s$ on $\mathbb{Z}_q^n \times \mathbb{Z}_p$ outputs $(a, \lfloor \langle a, s \rangle \rceil_p)$ with $a$ uniform in $\mathbb{Z}_q^n$. For a given distribution on $s$, the decision $\mathrm{LWR}_{n,q,p}$ problem is to distinguish, with advantage non-negligible in $n$, any desired polynomial number of independent samples of $L_s$ from the same number of independent uniform samples of $\mathbb{Z}_q^n \times \mathbb{Z}_p$. Call a distribution $\chi$ over $\mathbb{Z}$ $B$-bounded if $\Pr_{x \sim \chi}[\lvert x \rvert > B] \le \mathrm{negl}(n)$. If $\chi$ is efficiently sampleable and $B$-bounded and $q \ge p \cdot B \cdot n^{\omega(1)}$, then for every distribution on the secret $s$, solving decision $\mathrm{LWR}_{n,q,p}$ is at least as hard as solving decision $\mathrm{LWE}_{n,q,\chi}$ for the same distribution on $s$; the reduction maps each LWE sample $(a, b)$ to $(a, \lfloor b \rceil_p)$. The same holds for the ring variants. In this regime the rounding $\lfloor u \rceil_p$ of a uniform $u \in \mathbb{Z}_q$ is within statistical distance less than $p/q = n^{-\omega(1)}$ of uniform on $\mathbb{Z}_p$, and exactly uniform when $p$ divides $q$; for small moduli it need not be close to uniform, as $q = 3$, $p = 2$ shows.

## Expansion

Given pairs $(a_i, b_i)$ that are either LWE samples $b_i = \langle a_i, s \rangle + x_i$ with $x_i \sim \chi$ or uniform, output $(a_i, \lfloor b_i \rceil_p)$. In the uniform case the output is $(a, \lfloor u \rceil_p)$ with $u$ uniform, which is within statistical distance $p/q$ per sample of uniform on $\mathbb{Z}_q^n \times \mathbb{Z}_p$. In the LWE case, $\lfloor \langle a, s \rangle + x \rceil_p$ differs from $\lfloor \langle a, s \rangle \rceil_p$ only if $\langle a, s \rangle$ lies within distance $B$ of a rounding boundary; the proof defines this as a bad event and bounds its probability through a sequence of games, using that a value that is uniform, or indistinguishable from uniform, hits a boundary region of total size about $2pB$ with probability about $2pB/q = n^{-\omega(1)}$, so that with polynomially many samples the bad event remains negligible. The error terms need not even be independent, only bounded by $B$ with overwhelming probability.

Key unstated prerequisites needed before this node is ready for formalization:

- The rounding map $\lfloor \cdot \rceil_p$ from $\mathbb{Z}_q$ to $\mathbb{Z}_p$ and the rounded-uniform distribution.
- Decision LWE with a $B$-bounded error distribution and a fixed number of samples.
- Statistical distance bounds for rounding near boundaries and the condition $q \ge p B n^{\omega(1)}$.

## Depends on

- [Regev's quantum worst-case to average-case reduction for LWE](regev-worst-case-reduction.md)

## Proof depends on

- [Regev's quantum worst-case to average-case reduction for LWE](regev-worst-case-reduction.md)

## Sources

- A. Banerjee, C. Peikert and A. Rosen, "Pseudorandom Functions and Lattices", Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, 719–737, [https://doi.org/10.1007/978-3-642-29011-4_42](https://doi.org/10.1007/978-3-642-29011-4_42) (Definition 3.1 and Theorem 3.2; the pseudorandom functions of §§4–5 are separate results, numbered as in the full version).
