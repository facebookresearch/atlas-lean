# Finite-rank singular projections in positive energy windows

In $L^2(\mathbb R^n)$ let $H_0=-\Delta$ and $H=H_0+V$ on $H^2(\mathbb R^n)$. Assume the real multiplication operator $V$ has relative operator bound below one: $H^2\subset D(V)$ and $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ there for constants $0\le a<1$, $b\ge0$. Assume short range, meaning that $r\mapsto\|\mathbf1_{\{|x|\ge r\}}V(H_0+iI)^{-1}\|$ is integrable in $dr$ on $[0,\infty)$. Fix $0<a_0<b_0<\infty$. Let $E_H$ be the projection-valued measure of $H$, and let $P^{\rm sc}$ and $P^{\rm pp}$ project onto its singular continuous and pure point subspaces, respectively. In the first subspace the scalar spectral measures are atomless and singular with respect to Lebesgue measure; the second is the closed span of eigenvectors. Both $P^{\rm sc}E_H((a_0,b_0))$ and $P^{\rm pp}E_H((a_0,b_0))$ have finite rank. The singular continuous projection on this interval is consequently zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): apply the real weak-derivative definition at order two componentwise for this complex operator domain.

## Proof depends on

- [Compactness of the channel-localized wave difference](compactness-of-the-channel-localized-wave-difference.md): on the projected singular space the wave terms disappear, leaving a sum of the two matched compact differences multiplied on the left by the projection.
- [Compact operators as a closed star ideal](../../../operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md)
- [Riesz–Schauder theorem, kernel part](../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/finite-dimensional-ker.md): a compact projection has finite-dimensional range because its range is the eigenspace for eigenvalue one; the zero projection has zero range.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): choose a smooth compactly supported energy cutoff equal to one throughout the window. The spectral calculus then identifies the window projection with its product with this cutoff.

## Expansion

Attach the reducing-range intertwining and pure absolute continuity of the free operator (Theorems 12.2 and 7.17), the identity $P_++P_-=I$ from (12.26), and compactness of the continuous calculus difference in Lemma 12.9 used on p. 291.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=303), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, proof immediately preceding Theorem 12.11, p. 291; spectral subspaces and their projections in §3.3, (3.86)–(3.88), pp. 118–119; compact comparison of the two calculi in Lemma 12.9, p. 290.
