# Non-effective étale descent for projective morphisms

There exists an étale covering $X \to S$ of schemes and a descent datum $(V/X, \varphi)$ relative to $X \to S$ whose structure morphism $V \to X$ is projective, yet $(V/X, \varphi)$ is not effective in the category of schemes.

Unlike affine and quasi-affine morphisms (or projective morphisms equipped with a compatible descent datum on a relatively ample invertible sheaf), arbitrary projective morphisms fail to satisfy effective descent even for étale coverings.

**Theorem (Non-effective étale descent of projective morphisms).** There exists a smooth quasi-projective $\mathbb{C}$-scheme $S$, a surjective étale covering $X \to S$, and a descent datum $(V/X, \varphi)$ relative to $X \to S$ with $V \to X$ projective that is **not effective** in the category of schemes.

**Explicit Hironaka-type construction.** Let $G = \mathbb{Z}/2\mathbb{Z} = \{1, g\}$ act on $\mathbb{P}^3_{\mathbb{C}}$ by $g[x : y : z : w] = [y : x : w : z]$, with fixed locus the two disjoint lines $L_1 = \{[x : x : z : z]\}$ and $L_2 = \{[x : -x : z : -z]\}$. Set $Y = \mathbb{P}^3_{\mathbb{C}} \setminus (L_1 \cup L_2)$ and $S = Y/G$, so $Y \to S$ is a finite étale $G$-torsor. Let $C = \{xy = z^2, w = 0\}$ and $D = \{xy = w^2, z = 0\}$ be the $G$-conjugate smooth conics in $Y$ meeting transversely at $P = [1 : 0 : 0 : 0]$ and $Q = [0 : 1 : 0 : 0] = g(P)$. Construct $V_Y \to Y$ by blowing up $D$ and then the strict transform of $C$ over $Y \setminus \{P\}$, and blowing up $C$ and then the strict transform of $D$ over $Y \setminus \{Q\}$. The $G$-action lifts to $V_Y$, giving a proper (non-projective) morphism $V_Y \to Y$ with a descent datum $(V_Y/Y, \varphi_Y)$ relative to $Y \to S$. Pulling back to the disjoint-union open cover $X = (Y \setminus \{P\}) \amalg (Y \setminus \{Q\}) \to Y \to S$ yields a surjective étale (non-finite) covering $X \to S$ and a descent datum $(V/X, \varphi)$ with $V \to X$ **projective** (a blowup on each component).

If $(V/X, \varphi)$ were effective with descended scheme $U \to S$, then $U$ would be the scheme quotient $V_Y/G$. On the inverse image $E \subset V_Y$ of $C \cup D$, the fibers over $P$ and $Q$ are unions of lines $L_0 \cup M_0$ and $g(M_0) \cup g(L_0)$ satisfying the rational equivalence $L_0 + g(L_0) \sim 0$ on $E$, and $L_0 \cup g(L_0)$ descends by affine descent of closed subschemes to a curve $L_1 \subset U$. Choosing a function $f \in \mathcal{O}_{U, R}$ at a point $R \in L_1$ vanishing at $R$ but not on $L_1$ produces an effective local divisor meeting $L_1$ properly, whose pullback gives an invertible sheaf of strictly positive degree on $L_0 + g(L_0)$, contradicting $L_0 + g(L_0) \sim 0$ on $E$.

## Depends on

- [Effective fpqc descent for quasi-affine morphisms](effective-fpqc-descent-for-quasi-affine-morphisms.md)
- [Effective](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/effective.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)

## Proof depends on

- [Effective fpqc descent for affine morphisms](effective-fpqc-descent-for-affine-morphisms.md)
- [Effective fpqc descent for quasi-affine morphisms](effective-fpqc-descent-for-quasi-affine-morphisms.md)
- [Effective](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/effective.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 08KF](https://stacks.math.columbia.edu/tag/08KF)).
- S. Bosch, W. Lütkebohmert, and M. Raynaud, [*Néron Models*](https://doi.org/10.1007/978-3-642-51438-8), Ergebnisse der Math. 21, Springer, 1990, §6.7, pp. 166–169.
- R. Hartshorne, [*Algebraic Geometry*](https://doi.org/10.1007/978-1-4757-3849-0), Springer GTM 52, 1977, Appendix B, Example 3.4.2, pp. 443–444.
