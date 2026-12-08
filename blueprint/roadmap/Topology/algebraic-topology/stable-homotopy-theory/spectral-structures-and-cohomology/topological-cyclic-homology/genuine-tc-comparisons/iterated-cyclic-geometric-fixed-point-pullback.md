# Iterated pullbacks compute cyclic genuine fixed points

Let $p$ be prime, $n\ge 1$, $G=C_{p^n}$, and let $X$ be a genuine $G$-spectrum. For $0\le i\le n$, put $H_i=C_{p^i}$, $G_i=G/H_i$, and $X_i=\Phi^{H_i}X$ as a genuine $G_i$-spectrum; $H_0=1$ and $X_0=X$. Assume that the underlying spectra of $X_i$ are bounded below for $0\le i<n$; no such hypothesis is made on $X_n$. Write $U_i$ for passage from a genuine $G_i$-spectrum to its underlying spectrum with $G_i$-action.

For $0\le i<n$ put $A_i=(U_iX_i)^{hG_i}$, and put $A_n=X_n$. For $1\le i\le n$, put $K_i=H_i/H_{i-1}\subseteq G_{i-1}$; this has order $p$ and $G_{i-1}/K_i=G_i$. Set $B_i=((U_{i-1}X_{i-1})^{tK_i})^{hG_i}$. Then $X^G$ is canonically equivalent to the homotopy limit in spectra of the finite zigzag

$$
A_0\longrightarrow B_1\longleftarrow A_1\longrightarrow\cdots\longrightarrow B_n\longleftarrow A_n.
$$

The map $A_{i-1}\to B_i$ is the canonical map from $G_{i-1}$-homotopy fixed points to the relative Tate term, via iterated homotopy fixed points: take $G_i$-homotopy fixed points of $(U_{i-1}X_{i-1})^{hK_i}\to (U_{i-1}X_{i-1})^{tK_i}$. By transitivity of geometric fixed points, $\Phi^{K_i}X_{i-1}\simeq X_i$ as genuine $G_i$-spectra. Under this identification the other map $A_i\to B_i$ is obtained by taking $G_i$-homotopy fixed points of the $G_i$-equivariant comparison $U_i X_i\to (U_{i-1}X_{i-1})^{tK_i}$ induced by the Borel-completion unit on geometric $K_i$-fixed points. For $i=n$, $G_n=1$, so this last map starts at $X_n$ without any remaining fixed-point operation.

## Proof sketch

At each step apply the bounded-below pullback to the genuine $G_{i-1}$-spectrum $X_{i-1}$ and its order-$p$ subgroup $K_i$. This gives $X_{i-1}^{G_{i-1}}\simeq A_{i-1}\times_{B_i}X_i^{G_i}$ with the map on the right factoring through $A_i$ by the genuine-to-Borel comparison. At $i=n$ this factorization is through $A_n=X_n$. Substituting these pullback descriptions gives the zigzag limit with its canonical cone from $X^G$. For $n=1$ this is the single pullback $A_0\times_{B_1}A_1$.

## Depends on

- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)
- [Composition of normal geometric fixed points](../../../../homotopy-theory/equivariant-homotopy-theory/quotient-fixed-points-and-inflation/normal-geometric-fixed-point-composition.md)

## Proof depends on

- [The bounded-below cyclic fixed-point pullback](bounded-below-cyclic-fixed-point-pullback.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Corollary II.4.7 and its ladder, pp. 263–264; Proposition II.4.6 for the successive squares and Remark II.4.8 for the residual equivariance of the comparison maps.
