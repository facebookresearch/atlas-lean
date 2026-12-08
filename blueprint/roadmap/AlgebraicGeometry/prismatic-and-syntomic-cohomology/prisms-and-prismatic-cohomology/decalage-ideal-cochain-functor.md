# The ideal decalage cochain functor

Let $R$ be a commutative ring, $I\subset R$ an effective Cartier ideal, and $K^\bullet$ a cochain complex with termwise $I$-torsion-free modules. In $K^\bullet[1/I]$ set

$$
(\eta_I K)^n=\{x\in I^nK^n : dx\in I^{n+1}K^{n+1}\},
$$

using the inverse powers of the invertible ideal for $n<0$. The differential is the restriction of that of $K^\bullet[1/I]$. The construction on such representatives induces $L\eta_I$ on $D(R)$.

## Construction

The ideal powers embed as the corresponding tensor lines in the localization. The differential lands in the next term by the defining condition and $d^2=0$. The cohomology calculation identifies $H^n(\eta_I K)$ with $(H^n(K)/H^n(K)[I])\otimes_R I^n$, where $H^n(K)[I]$ consists of elements killed by $I$. Thus quasi-isomorphisms of the torsion-free representatives become quasi-isomorphisms under $\eta_I$, giving the derived functor independently of the filtered connective-cover description.

## Depends on

- [Cartier ideals](../../../RingTheory/not-yet-classified/bounded-prisms/is-cartier-ideal.md)
- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)

## Proof depends on

- [Quasi-isomorphisms](../../../CategoryTheory/homological-algebra/complexes-and-homology/quasi-iso.md)

## Sources

- B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral $p$-adic Hodge theory*, Publ. Math. IHÉS **129** (2019), 199–310 — [published edition](https://www.numdam.org/item/10.1007/s10240-019-00106-9.pdf), the definition in the proof of Proposition 5.8, p. 239.
- B. Bhatt, M. Morrow and P. Scholze, *Integral $p$-adic Hodge theory*, Publ. Math. IHÉS **128** (2018), 219–397 — [published article](https://doi.org/10.1007/s10240-018-0101-9), Definition 6.2, Remark 6.3, Lemma 6.4 and Corollary 6.5 (cohomology and descent to the derived category).
