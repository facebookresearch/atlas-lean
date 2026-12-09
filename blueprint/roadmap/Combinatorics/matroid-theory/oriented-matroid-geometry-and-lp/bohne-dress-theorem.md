# Bohne–Dress theorem for zonotopal tilings

For any finite simple real vector configuration $V$ (nonzero, pairwise linearly independent vectors), the poset of all zonotopal tilings of the zonotope $Z(V)$ (ordered by refinement) is canonically isomorphic to the poset of all single-element liftings of the realizable oriented matroid $M(V)$ (ordered by weak maps).

Let $V = (v_e)_{e \in E}$ be a finite simple vector configuration spanning $\mathbb{R}^d$ ($d \ge 1$), that is, its vectors are nonzero and no two of them are linearly dependent, with associated rank-$d$ realizable oriented matroid $M = M(V)$ and [zonotope](zonotopes-and-zonotopal-tilings.md) $Z(V)$. To every single-element lifting $\widehat{M}$ of $M$ on $E \sqcup \{g\}$ (with $\widehat{M} / g = M$ and $g$ not a loop), associate the collection of tiles

$$
\mathcal{T}(\widehat{M}) = \{F(Y|_E) : Y \in \mathcal{L}(\widehat{M}),\; Y(g) = +\}.
$$

Then:

1. For every single-element lifting $\widehat{M}$ of $M$, $\mathcal{T}(\widehat{M})$ is a zonotopal tiling of $Z(V)$, with the trivial lifting ($g$ a coloop) corresponding to the trivial one-tile subdivision $\{Z(V)\}$ and minimal elements in the weak-map order of single-element liftings corresponding to fine zonotopal tilings.
2. The correspondence $\widehat{M} \mapsto \mathcal{T}(\widehat{M})$ is an isomorphism of partially ordered sets between the poset of all single-element liftings of $M$ (under the weak-map order) and the poset of all zonotopal tilings of $Z(V)$ (ordered by refinement).
3. Under this bijection, **regular (coherent)** zonotopal tilings (induced by projecting the lower faces of a lifted $(d + 1)$-dimensional zonotope $Z(\widehat{V})$ for a lift $\widehat{V} = ((v_e, h_e))_{e \in E}$ of $V$) correspond precisely to single-element liftings of $M$ realized by a vector lift $((v_e, h_e))_{e \in E} \cup \{(0, 1)\}$ of the given configuration $V$.

## Expansion

A complete expansion breaks the Bohne–Dress theorem into modular sub-results following Richter-Gebert & Ziegler (1994), Ziegler (1995) Lecture 7, and Huber–Rambau–Santos (2000):

- **Localization characterization of single-element liftings** (BLSWZ §7.1): prove that single-element liftings $\widehat{M}$ of $M$ (dually, single-element extensions of $M^*$) correspond bijectively to localizations $\sigma \colon \mathcal{C}(M) \to \{+, -, 0\}$ compatible on every corank-2 restriction (dual to colines of $M^*$).
- **Lifting-to-tiling theorem** (Richter-Gebert & Ziegler 1994, §2, Theorem 2.1): using the Folkman–Lawrence topological representation of $\widehat{M}$ in $S^d$ (where the upper hemisphere $\{Y(g) = +\}$ forms a regular CW $d$-ball whose boundary is the spherical arrangement of $M$), prove that the map $Y \mapsto F(Y|_E)$ covers $Z(V)$ with face-to-face intersection, yielding a zonotopal tiling.
- **Inverse tiling-to-lifting construction** (Richter-Gebert & Ziegler 1994, §4; Huber–Rambau–Santos 2000, Theorem 4.3 via the Cayley trick and Lawrence polytopes): given any zonotopal tiling $\mathcal{T}$ of $Z(V)$, prove that the sign vectors of its cells (augmented by $Y(g) = +$), together with their opposites ($Y(g) = -$) and the covectors of $M$ ($Y(g) = 0$), satisfy the covector axioms (L0)–(L3) and recover $\widehat{M}$ uniquely, respecting refinement and the weak-map order.

## Depends on

- [Zonotopes, zonotopal tilings, and single-element liftings](zonotopes-and-zonotopal-tilings.md)
- [Covector, vector, and tope axioms for oriented matroids](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md)

## Proof depends on

- [Zonotopes, zonotopal tilings, and single-element liftings](zonotopes-and-zonotopal-tilings.md)
- [Folkman–Lawrence topological representation theorem](folkman-lawrence-topological-representation.md)
- [Exact dual of a finite oriented matroid](../oriented-matroid-axioms-and-duality/exact-dual-oriented-matroid.md)

## Sources

- Jürgen Richter-Gebert and Günter M. Ziegler, "Zonotopal tilings and the Bohne–Dress theorem", *Contemporary Mathematics* 178 (1994), 211–232, Theorems 1.7, 1.8, and 2.1, <https://doi.org/10.1090/conm/178/01902>.
- Birkett Huber, Jörg Rambau, and Francisco Santos, "The Cayley Trick, lifting subdivisions and the Bohne–Dress theorem on zonotopal tilings", *Journal of the European Mathematical Society* 2(2) (2000), 179–198, Theorem 4.3, <https://doi.org/10.1007/s100970000018>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§2.2 and 7.1, Theorem 2.2.13, <https://doi.org/10.1017/CBO9780511586507>.
- Günter M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Theorem 7.32, <https://doi.org/10.1007/978-1-4613-8431-1>.
