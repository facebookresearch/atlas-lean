# Integral third Stiefel–Whitney obstruction to Spin-c structures

An oriented manifold admits a $\mathrm{Spin}^c$ structure if and only if its second Stiefel–Whitney class is the mod-$2$ reduction of an integral cohomology class—equivalently, its third integral Stiefel–Whitney class $W_3(TM) = \beta(w_2(TM)) \in H^3(M; \mathbb{Z})$ vanishes.

Let $(M, g)$ be a smooth oriented paracompact $n$-dimensional Riemannian manifold ($n \ge 1$), and let $\beta : H^2(M; \mathbb{Z}/2\mathbb{Z}) \to H^3(M; \mathbb{Z})$ be the Bockstein homomorphism associated with the short exact coefficient sequence $0 \to \mathbb{Z} \xrightarrow{\times 2} \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$.

**Theorem ($\mathrm{Spin}^c$ obstruction and existence).**

1. **Integral obstruction:** $(M, g)$ admits a $\mathrm{Spin}^c$ structure if and only if $w_2(TM)$ lies in the image of the reduction homomorphism $H^2(M; \mathbb{Z}) \to H^2(M; \mathbb{Z}/2\mathbb{Z})$, equivalently if and only if the third integral Stiefel–Whitney class vanishes:

$$
W_3(TM) = \beta\bigl(w_2(TM)\bigr) = 0 \in H^3(M; \mathbb{Z}).
$$

2. **Determinant line bundle and classification:** When $W_3(TM) = 0$, the integral classes $c \in H^2(M; \mathbb{Z})$ with $c \equiv w_2(TM) \pmod 2$ are precisely the first Chern classes $c_1(L)$ of determinant line bundles of $\mathrm{Spin}^c$ structures on $(M, g)$, and twisting by complex line bundles makes the set of isomorphism classes of $\mathrm{Spin}^c$ structures an affine torsor (simply transitive action) over $H^2(M; \mathbb{Z})$; twisting by $a \in H^2(M; \mathbb{Z})$ shifts $c_1(L)$ by $2a$, so when $H^2(M; \mathbb{Z})$ has no $2$-torsion (in particular when $H^1(M; \mathbb{Z}/2\mathbb{Z}) = 0$) the first Chern class $c_1(L)$ uniquely determines the $\mathrm{Spin}^c$ structure.
3. **Almost-complex and four-dimensional manifolds:** Every almost-complex manifold admits a canonical $\mathrm{Spin}^c$ structure (induced by the unitary lift $\mathrm{U}(m) \to \mathrm{Spin}^c(2m)$) with determinant line bundle $L = \Lambda^{m}_{\mathbb{C}}(TM)$ ($c_1(L) = c_1(TM)$), and every compact oriented smooth $4$-manifold admits a $\mathrm{Spin}^c$ structure (Hirzebruch–Hopf).

## Expansion

A proof requires establishing the following algebraic-topology prerequisites before decomposing into leaf theorem pages:

1. **Bockstein long exact sequence:** Exactness of $H^2(M; \mathbb{Z}) \xrightarrow{\bmod 2} H^2(M; \mathbb{Z}/2\mathbb{Z}) \xrightarrow{\beta} H^3(M; \mathbb{Z})$ and matching of the connecting map from $1 \to \mathrm{U}(1) \to \mathrm{Spin}^c(n) \to \mathrm{SO}(n) \to 1$ with $W_3(TM)$ via $H^2(M; \underline{\mathrm{U}(1)}) \cong H^3(M; \mathbb{Z})$.
2. **Mod-$2$ reduction of $c_1$:** Identification $c_1(E) \equiv w_2(E) \pmod 2$ for complex vector bundles, applied to the determinant line bundle $L$ and to the canonical lift of $\mathrm{U}(m)$ on almost-complex manifolds.
3. **Wu formula and $4$-manifold existence (Hirzebruch–Hopf):** Proof that on any compact oriented smooth $4$-manifold $W_3(TM) = 0$ (equivalently $w_2(TM)$ lifts to a characteristic integral class in $H^2(M; \mathbb{Z})$).

## Depends on

- [Spin-c structure on an oriented Riemannian manifold](spinc-structure-on-oriented-riemannian-manifold.md)
- [Stiefel–Whitney obstruction and classification of Spin structures](stiefel-whitney-obstruction-to-spin-structures.md)

## Proof depends on

- [Spin-c structure on an oriented Riemannian manifold](spinc-structure-on-oriented-riemannian-manifold.md)
- [Stiefel–Whitney obstruction and classification of Spin structures](stiefel-whitney-obstruction-to-spin-structures.md)
- [Chern classes via Chern–Weil theory](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Appendix D (pp. 390–401).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
- F. Hirzebruch and H. Hopf, [*Felder von Flächenelementen in 4-dimensionalen Mannigfaltigkeiten*](https://doi.org/10.1007/BF01342942), Mathematische Annalen 136 (1958), 156–172.
