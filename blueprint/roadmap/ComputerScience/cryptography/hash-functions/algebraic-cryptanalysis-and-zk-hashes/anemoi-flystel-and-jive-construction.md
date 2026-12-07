# Anemoi permutation, Flystel S-box, and Jive compression mode

Anemoi uses the Flystel construction over $\mathbb{F}_q^2$, exploiting CCZ equivalence between an Open Flystel permutation of high algebraic degree and a low-degree Closed Flystel map verifiable by degree-$\alpha$ equations in ZK circuits, paired with the Jive compression mode.

Let $\mathbb{F}_q$ be a finite field, fix a generator $g \in \mathbb{F}_q^{\times}$, and set $E(z) = z^\alpha$ with $\gcd(\alpha, q - 1) = 1$. Over a large odd prime field $\mathbb{F}_p$, Anemoi defines the quadratic polynomials $Q_\gamma(y) = g y^2 + g^{-1}$ ($\gamma = g^{-1}$) and $Q_\delta(v) = g v^2$ ($\delta = 0$); over a binary extension field $\mathbb{F}_{2^m}$ (where squaring is $\mathbb{F}_2$-linear), Anemoi replaces them with cubic polynomials $Q_\gamma(y) = g y^3 + g^{-1}$ and $Q_\delta(v) = g v^3$.

1. **Open Flystel permutation $H : \mathbb{F}_q^2 \to \mathbb{F}_q^2$:** On input $(x, y) \in \mathbb{F}_q^2$, compute three Feistel-like steps:

$$
u = x - Q_\gamma(y), \qquad v = y - E^{-1}(u), \qquad u' = u + Q_\delta(v),
$$

returning $(u', v)$. Over odd prime fields $\mathbb{F}_p$, because $E^{-1}(u) = u^{1/\alpha}$ has exponent $\alpha^{-1} \bmod (p - 1)$, $H$ has algebraic degree at least $\alpha^{-1} \bmod (p - 1)$ (and conjecturally near-maximal) in both directions.
2. **Closed Flystel map and CCZ verification relation:** Eliminating $u$ yields the equivalent low-degree verification equations between input $(x, y)$ and output $(u', v)$:

$$
E(y - v) + Q_\gamma(y) = x, \qquad E(y - v) + Q_\delta(v) = u',
$$

defining the CCZ-equivalent *Closed Flystel* map $\mathcal{V} : (y, v) \mapsto (E(y - v) + Q_\gamma(y),\ E(y - v) + Q_\delta(v)) = (x, u')$, which costs only degree-$\alpha$ (and degree-$2$/$3$) constraints per S-box in Plonkish/R1CS circuits.
3. **Anemoi permutation and Jive compression:** Anemoi iterates $N$ rounds on $2\ell$ field elements $(\mathbf{x}, \mathbf{y}) \in \mathbb{F}_q^\ell \times \mathbb{F}_q^\ell$ applying round constants, an MDS linear layer with a pseudo-Hadamard transform, and $\ell$ parallel Open Flystel S-boxes yielding output $(\mathbf{u}', \mathbf{v}) = \Pi_{\mathrm{Anemoi}}(\mathbf{x}, \mathbf{y})$. The *Jive* $2$-to-$1$ compression mode maps $(\mathbf{x}, \mathbf{y}) \in \mathbb{F}_q^{2\ell}$ to $\mathbb{F}_q^\ell$ by componentwise vector addition:

$$
\mathrm{Jive}_2(\mathbf{x}, \mathbf{y}) = \mathbf{x} + \mathbf{y} + \mathbf{u}' + \mathbf{v} \in \mathbb{F}_q^\ell.
$$

## Depends on

- [Structural properties of SPNs and Feistel networks](../../symmetric-key/block-cipher-constructions/spn-and-feistel-structure.md)

## Proof depends on

None.

## Sources

- C. Bouvier, P. Briaud, P. Chaidos, L. Perrin, R. Salen, V. Velichkov, and D. Willems, "New Design Techniques for Efficient Arithmetization-Oriented Hash Functions: Anemoi Permutations and Jive Compression Mode", *CRYPTO 2023*, LNCS 14083, Springer, 2023, Sections 3–5, Definition 2 ([DOI 10.1007/978-3-031-38548-3_17](https://doi.org/10.1007/978-3-031-38548-3_17)).
