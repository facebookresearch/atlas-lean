# Milnor's exact sequence for $K_n^M(F(t))$

For any field $F$ and $n \ge 1$, the residue maps at monic irreducible polynomials $\pi \in F[t]$ fit into a split short exact sequence $0 \to K_n^M(F) \to K_n^M(F(t)) \to \bigoplus_\pi K_{n-1}^M(F[t]/(\pi)) \to 0$.

Let $F$ be a field, let $F(t)$ be the rational function field in one indeterminate over $F$, and let $\mathcal{P}$ be the set of all monic irreducible polynomials $\pi \in F[t]$, each defining a discrete valuation $v_\pi$ on $F(t)$ with finite field extension $\kappa(\pi) = F[t]/(\pi)$ of $F$.

**Theorem (Milnor).** For every integer $n \ge 1$, the natural inclusion $K_n^M(F) \to K_n^M(F(t))$ and the direct sum of Milnor residue homomorphisms $\partial_\pi = \partial_{v_\pi}$ form a split short exact sequence of abelian groups:

$$0 \longrightarrow K_n^M(F) \longrightarrow K_n^M(F(t)) \xrightarrow{\;\bigoplus_{\pi \in \mathcal{P}} \partial_\pi\;} \bigoplus_{\pi \in \mathcal{P}} K_{n-1}^M(\kappa(\pi)) \longrightarrow 0.$$

Here every $\alpha \in K_n^M(F(t))$ has $\partial_\pi(\alpha) = 0$ for all but finitely many $\pi \in \mathcal{P}$, and specialization at the infinite place $v_\infty$ (using the uniformizer $t^{-1}$) provides a splitting $s_\infty : K_n^M(F(t)) \to K_n^M(F)$ of the left inclusion.

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Milnor residue homomorphism and tame symbol for discrete valuations](tame-symbol-and-milnor-residue-homomorphism.md)

## Proof depends on

- [Steinberg symbol identities and graded-commutativity of $K_*^M(F)$](steinberg-symbol-identities-in-milnor-k-theory.md)
- [Milnor residue homomorphism and tame symbol for discrete valuations](tame-symbol-and-milnor-residue-homomorphism.md)

## Sources

- John Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970), 318–344 ([doi:10.1007/BF01425486](https://doi.org/10.1007/BF01425486)), Theorem 2.3, pp. 324–327.
- Philippe Gille and Tamás Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Cambridge Studies in Advanced Mathematics 165, Cambridge University Press, 2017 ([doi:10.1017/9781316661277](https://doi.org/10.1017/9781316661277)), Theorem 7.2.1, pp. 217–221.
