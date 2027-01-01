# Relative compactness of the atomic localization error

Write $x=(x_1,\ldots,x_N)\in(\mathbb R^3)^N$. On $L^2(\mathbb R^{3N})$ take the fixed-nucleus Hamiltonian $H=H_0-\sum_j\gamma_{ne}/|x_j|+\sum_{j<k}\gamma_{ee}/|x_j-x_k|$ on $H^2(\mathbb R^{3N})$, with $H_0=-\sum_j\Delta_j$ and positive coupling constants. Use the smooth real cutoffs $0\le\phi_j\le1$ with $\sum_j\phi_j^2=1$, $\nabla\phi_j\to0$ at infinity, and $|x_j|\ge C|x|$ on $\operatorname{supp}\phi_j\cap\{|x|\ge1\}$ for some $0<C<N^{-1/2}$. Then the localization error multiplier

$$K=\sum_{j=1}^N\left(\phi_j^2\frac{\gamma_{ne}}{|x_j|}+|\nabla\phi_j|^2\right)$$

is relatively compact with respect to $H$: $K(H-iI)^{-1}$ is compact. The attraction is subtracted in $H$, while its localized magnitude enters $K$ with a plus sign.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): at $k=p=2$, apply the weak-derivative definition to the real and imaginary parts for complex $L^2$.
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../finite-rank-closure/is-compact-operator-iff-mem-topological.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Vanishing resolvent tails imply relative compactness](vanishing-resolvent-tails-imply-relative-compactness.md): apply the criterion to each localized nuclear term using its zero free relative bound and to each bounded gradient-square multiplier using its vanishing exterior supremum.
- [Compact operators as a closed star ideal](../../calkin/compact-endomorphism-closed-star-ideal.md): sum the compact products for the finitely many localization terms.
- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): on the exterior support of a cutoff the nuclear multiplier is bounded by $\gamma_{ne}/(CR)$; no such global bound is assumed at the nucleus.
- [Self-adjointness of the free Laplacian](../../../integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Relative bound from resolvents at large parameters](../relative-bounds-and-compact-resolvent-products/relative-bound-from-high-energy-resolvents.md)
- [Banach's fixed-point theorem: existence](../../../../fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Surjectivity at conjugate shifts implies self-adjointness](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/surjective-shifts-imply-self-adjointness.md)
- [The spectrum of a self-adjoint operator from its interval projections](../../../spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)
- [Relative compactness after changing the reference operator](../relative-bounds-and-compact-resolvent-products/compactness-after-changing-the-reference-operator.md)

## Expansion

The remaining prerequisite is that the $N$-body Coulomb potential $V^{(N)}$ is $H_0$-bounded with relative operator bound zero on $L^2(\mathbb R^{3N})$ (Theorem 11.1, p. 277).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, (11.6)–(11.8), Theorem 11.1, p. 277; §11.2, Lemma 11.4, (11.14)–(11.16), Lemma 11.5 and its application to $K$, pp. 279–281; §6.4, Lemma 6.23, p. 173. Teschl invokes Lemma 7.21 directly for the bounded gradient-square terms; they also satisfy the tail criterion of Lemma 11.5.
