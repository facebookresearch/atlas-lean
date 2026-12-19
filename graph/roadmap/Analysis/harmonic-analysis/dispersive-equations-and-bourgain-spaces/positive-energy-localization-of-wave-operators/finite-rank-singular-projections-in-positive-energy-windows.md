# Finite-rank singular projections in positive energy windows

In $L^2(\mathbb R^n)$ let $H_0=-\Delta$ and $H=H_0+V$ on $H^2(\mathbb R^n)$. Assume the real multiplication operator $V$ has relative operator bound below one: $H^2\subset D(V)$ and $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ there for constants $0\le a<1$, $b\ge0$. Assume short range, meaning that $r\mapsto\|\mathbf1_{\{|x|\ge r\}}V(H_0+iI)^{-1}\|$ is integrable in $dr$ on $[0,\infty)$. Fix $0<a_0<b_0<\infty$. Let $E_H$ be the projection-valued measure of $H$, and let $P^{\rm sc}$ and $P^{\rm pp}$ project onto its singular continuous and pure point subspaces, respectively. In the first subspace the scalar spectral measures are atomless and singular with respect to Lebesgue measure; the second is the closed span of eigenvectors. Both $P^{\rm sc}E_H((a_0,b_0))$ and $P^{\rm pp}E_H((a_0,b_0))$ have finite rank. The singular continuous projection on this interval is consequently zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): apply the real weak-derivative definition at order two componentwise for this complex operator domain.

## Proof depends on

- [Compactness of the channel-localized wave difference](compactness-of-the-channel-localized-wave-difference.md): on the projected singular space the wave terms disappear, leaving a sum of the two matched compact differences multiplied on the left by the projection.
- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md)
- [Riesz–Schauder theorem, kernel part](../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/finite-dimensional-ker.md): a compact projection has finite-dimensional range because its range is the eigenspace for eigenvalue one; the zero projection has zero range.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): choose a smooth compactly supported energy cutoff equal to one throughout the window. The spectral calculus then identifies the window projection with its product with this cutoff.
- [Wave-operator ranges lie in the absolutely continuous subspace](wave-operator-ranges-lie-in-the-absolutely-continuous-subspace.md)
- [Compact comparison of free and perturbed energy cutoffs](compact-comparison-of-free-and-perturbed-energy-cutoffs.md)

## Expansion


The wave-range lemma supplies the vanishing of both wave terms after projection onto either singular spectral subspace, and the compact comparison transfers the free cutoff to the perturbed cutoff. Attach the free dilation-channel partition $P_++P_-=I$ from (12.26) and the separate wave-range prerequisites: reducing-range intertwining (Theorem 12.2) and pure absolute continuity of the free Laplacian (Theorem 7.17).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=303), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, proof immediately preceding Theorem 12.11, p. 291; spectral subspaces and their projections in §3.3, (3.86)–(3.88), pp. 118–119; compact comparison of the two calculi in Lemma 12.9, p. 290.
