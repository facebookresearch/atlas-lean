# MAYO whipped Oil-and-Vinegar signature scheme

MAYO shrinks UOV public keys by choosing a small oil subspace $\mathcal{O}$ of dimension $o < m$ on which $\mathcal{P} : \mathbb{F}_q^n \to \mathbb{F}_q^m$ vanishes, then whipping $\mathcal{P}$ into a $k$-fold enlarged map $\mathcal{P}^* : \mathbb{F}_q^{kn} \to \mathbb{F}_q^m$ with $k o \ge m$ via fixed emulsification matrices.

Let $\mathbb{F}_q$ be a finite field (typically $\mathbb{F}_{16}$), and choose integer parameters $n, m, o, k \ge 1$ with $o < m$, $o < n$, and $k o \ge m$.

1. **Compact underlying Oil-and-Vinegar map:** Sample a homogeneous quadratic map $\mathcal{P} : \mathbb{F}_q^n \to \mathbb{F}_q^m$ that vanishes identically on a secret $o$-dimensional subspace $\mathcal{O} \subset \mathbb{F}_q^n$. Because $o < m$, $\mathcal{P}$ cannot be directly inverted on $\mathcal{O}$ by UOV linearization alone (the linear system would have $m$ equations in only $o$ unknowns), yet the public key size scales with $n$ rather than $k n$.
2. **Whipped map $\mathcal{P}^*$:** Fix $k(k+1)/2$ public *emulsification matrices* $E_{ij} \in \mathbb{F}_q^{m \times m}$ ($1 \le i \le j \le k$, constructed in MAYO as multiplication by monomials in $\mathbb{F}_q[z]/(f(z))$ so linear combinations are nonsingular). Define the whipped quadratic map $\mathcal{P}^* : (\mathbb{F}_q^n)^k \to \mathbb{F}_q^m$ by

$$
\mathcal{P}^*(x_1, \dots, x_k) = \sum_{i=1}^k E_{ii} \mathcal{P}(x_i) + \sum_{1 \le i < j \le k} E_{ij} \mathcal{P}'(x_i, x_j),
$$

where $\mathcal{P}'(x, y) = \mathcal{P}(x + y) - \mathcal{P}(x) - \mathcal{P}(y)$ is the polar bilinear map of $\mathcal{P}$.
3. **Trapdoor signing:** Write each block as $x_i = v_i + o_i$ with randomly chosen vinegar vectors $v_i \in \mathbb{F}_q^n$ and unknown oil vectors $o_i \in \mathcal{O}$. Because $\mathcal{P}(o_i) = 0$ and $\mathcal{P}'(o_i, o_j) = 0$ on $\mathcal{O}$, the equation $\mathcal{P}^*(v_1 + o_1, \dots, v_k + o_k) = t$ becomes an affine linear system of $m$ equations in the $k o \ge m$ oil coordinates, which is solvable with high probability whenever the emulsification matrices prevent rank collapse.

## Depends on

- [Oil-and-vinegar quadratic maps and the UOV trapdoor](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/oil-and-vinegar-maps.md)
- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)
- [UOV signing reduces to solving a linear system](../../signatures-and-protocols/post-quantum-signatures/uov-signatures/uov-signing-linearization.md)

## Proof depends on

None.

## Sources

- W. Beullens, "MAYO: Practical Post-Quantum Signatures from Oil-and-Vinegar Maps", *Selected Areas in Cryptography (SAC 2021)*, LNCS 13203, Springer, 2022, Sections 2–3 ([DOI 10.1007/978-3-030-99277-4_17](https://doi.org/10.1007/978-3-030-99277-4_17)).
