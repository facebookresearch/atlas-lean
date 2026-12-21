# Analytic cotangent dimension at a zero of the reduced gradient

Let $Q\in\mathbb C[z_1,\ldots,z_d]$ be nonzero, with $d\ge 1$, and let $q$ be the product of its distinct irreducible factors up to a nonzero constant. Put $X=\{z\in\mathbb C^d:Q(z)=0\}$. Suppose $w\in X$ and $\partial_j q(w)=0$ for every $1\le j\le d$.

Let $\mathfrak n_w$ be the ideal of functions vanishing at $w$ in the ring of holomorphic germs restricted to $X$ at $w$. Then the [analytic cotangent space](analytic-cotangent-space-of-a-set-germ.md) has dimension

$$
\dim_{\mathbb C}(\mathfrak n_w/\mathfrak n_w^2)=d.
$$

## Depends on

- [The radical of an element with unique factorization](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/element-radical.md)
- [Analytic cotangent space of a set germ](analytic-cotangent-space-of-a-set-germ.md)

## Proof depends on

- [Algebraic cotangent dimension at a zero of the reduced gradient](algebraic-cotangent-at-a-zero-of-the-reduced-gradient.md)
- [Map of conormal modules induced by a map of algebras](../../../../../RingTheory/algebras-and-differentials/conormal-modules-and-cotangent-complexes/conormal-module-of-an-ideal/map-induced-on-conormal-modules.md)

## Expansion

Supply the comparison step at the page break in the proof sketch of Lemma 7.6. For the maximal ideal $\mathfrak m_w$ of polynomial functions on $X$ vanishing at $w$, consider the map given by taking germs:

$$
\mathfrak m_w/\mathfrak m_w^2 \longrightarrow \mathfrak n_w/\mathfrak n_w^2.
$$

Link a settled result that accounts for equality of the two vector space dimensions here. Comparing only the dimensions of the local rings would not address these first-order classes.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, [*Analytic Combinatorics in Several Variables*](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=198), expanded second edition, Cambridge University Press, 2024, §7.2, proof sketch of Lemma 7.6, pp. 198–199 of the authors’ PDF. The sketch passes from the polynomial to the analytic cotangent dimension at the page break.
- Jean-Pierre Demailly, [*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf#page=99), version of 21 June 2012, Ch. II, §4.4, (4.28), p. 99, for the ring of holomorphic germs on the set.
