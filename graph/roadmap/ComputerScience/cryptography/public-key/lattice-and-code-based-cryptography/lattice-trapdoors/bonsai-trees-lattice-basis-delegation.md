# Bonsai trees: lattice basis delegation

Cash, Hofheinz, Kiltz and Peikert showed how to extend a short basis of a lattice to a short basis of any lattice of a higher-dimensional extension, and how to re-randomize short bases, the tools behind lattice-based hierarchical identity-based encryption.

**Theorem (Cash–Hofheinz–Kiltz–Peikert, 2012).** Let $n, q \ge 2$ be integers and for $A \in \mathbb{Z}_q^{n \times m}$ let $\Lambda^\perp(A) = \{z \in \mathbb{Z}^m : A z \equiv 0 \bmod q\}$; for a basis $S$ write $\lVert \tilde S \rVert$ for the largest Gram–Schmidt length. (a) Basis extension: there is a deterministic polynomial-time algorithm that, given $A \in \mathbb{Z}_q^{n \times m}$ whose columns generate $\mathbb{Z}_q^n$ (equivalently $A \mathbb{Z}^m = \mathbb{Z}_q^n$), an arbitrary $A' \in \mathbb{Z}_q^{n \times m'}$, and a basis $S$ of $\Lambda^\perp(A)$, outputs a basis $S'$ of $\Lambda^\perp(A \mid A') \subseteq \mathbb{Z}^{m + m'}$ with $\lVert \tilde S' \rVert = \lVert \tilde S \rVert$. (b) Basis randomization: there is a probabilistic polynomial-time algorithm that, given a basis $S$ of an $m$-dimensional lattice $\Lambda$ and a parameter $s \ge \lVert \tilde S \rVert \cdot \omega(\sqrt{\log n})$, outputs a basis $S'$ of $\Lambda$ with $\lVert S' \rVert \le s \sqrt m$ with overwhelming probability, and such that for any two bases $S_0, S_1$ of the same lattice and $s \ge \max_i \lVert \tilde S_i \rVert \cdot \omega(\sqrt{\log n})$, the outputs on $S_0$ and on $S_1$ are statistically close. (c) Generation: for $m \ge C n \log q$ with a suitable constant $C$, one can generate a statistically near-uniform $A \in \mathbb{Z}_q^{n \times m}$ together with a basis of $\Lambda^\perp(A)$ of Gram–Schmidt norm $O(\sqrt{n \log q})$.

## Expansion

For (a), since the columns of $A$ generate $\mathbb{Z}_q^n$, Gaussian elimination gives an integer matrix $W$ with $A W \equiv -A' \pmod q$, and the algorithm outputs the block matrix whose first block row is $(S \;\; W)$ and whose second block row is $(0 \;\; I)$. Every $(v, \bar v) \in \Lambda^\perp(A \mid A')$ satisfies $A(v - W \bar v) \equiv 0$, so $v - W \bar v = S z$ for an integer vector $z$ and $(v, \bar v) = S'(z, \bar v)$; hence $S'$ is a basis. Orthogonalizing its columns in order gives the Gram–Schmidt vectors of $S$ followed by unit vectors, and $\lVert \tilde S \rVert \ge 1$ because the product of the Gram–Schmidt lengths equals the determinant of the integer lattice $\Lambda^\perp(A)$, so $\lVert \tilde S' \rVert = \lVert \tilde S \rVert$. The generation hypothesis is necessary: for $n = m = m' = 1$, $A = [0]$ and $A' = [1]$, the extended lattice $\mathbb{Z} \times q\mathbb{Z}$ has determinant $q \ge 2$, so no basis can keep both Gram–Schmidt lengths at most $1$. For (b), sample short vectors from the discrete Gaussian $D_{\Lambda, s}$ with the GPV sampler until $m$ of them are linearly independent and convert them into a basis without increasing lengths; the output distribution depends only on $\Lambda$ and $s$. Signature and hierarchical encryption schemes built from these tools are separate results with their own parameters.

Key unstated prerequisites needed before this node is ready for formalization:

- Lattices $\Lambda^\perp(A)$, Gram–Schmidt norms of bases, and the generation condition $A \mathbb{Z}^m = \mathbb{Z}_q^n$.
- Discrete Gaussian sampling with a short basis (the GPV sampler) and conversion of short independent vectors into a basis.
- Trapdoor generation algorithms for uniformly distributed $A$.

## Depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)

## Proof depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [Micciancio–Peikert $G$-trapdoors and tagged parity-check matrices](micciancio-peikert-trapdoor.md)

## Sources

- D. Cash, D. Hofheinz, E. Kiltz and C. Peikert, "Bonsai Trees, or How to Delegate a Lattice Basis", J. Cryptology 25(4) (2012), 601–639, [https://doi.org/10.1007/s00145-011-9105-2](https://doi.org/10.1007/s00145-011-9105-2) (Proposition 3.1 (GenBasis), Lemma 3.2 (ExtBasis) and Lemma 3.3 (RandBasis)).
