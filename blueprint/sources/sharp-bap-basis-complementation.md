# Sharp basis complementation for separable BAP spaces

The articles develop the basis constants, finite-rank splitting, and sharp basis-complementation theorem of Mujica–Vieira, together with the coefficient-space and renorming arguments and the qualitative Pełczyński characterization. The proof of Theorem 1.1, the proposed reflexive refinement, and the holomorphic-function results in Section 2 have separate scopes.

## Sources

- J. Mujica and D. M. Vieira, *Schauder bases and the bounded approximation property in separable Banach spaces*, Studia Mathematica 196(1) (2010), 1–12 — [published edition](https://doi.org/10.4064/sm196-1-1). The basis constants and Theorem 1.2 are on p. 2; Corollary 1.3 and Lemma 1.4 begin on p. 3. The controlled rank-one expansion and its prefix bound are stated on p. 5; the coefficient space and its renorming are on pp. 5–7.
- Ju Myung Kim and Bentuo Zheng, *History, Developments and Open Problems on Approximation Properties*, Mathematics 8(7) (2020), 1117 — [published edition](https://doi.org/10.3390/math8071117), §1, Theorem 2, p. 2, for the qualitative equivalence in the separable case.
- Carl de Boor, [Math/CS 717 course text](https://pages.cs.wisc.edu/~deboor/717/book/5.pdf), Chapter V, Bounded Pointwise Convergence Theorem, pp. 84–85.

## Mathematical construction

For a separable real or complex Banach space with $\lambda$-BAP and $\epsilon>0$, Theorem 1.2 gives an isometric, contractively complemented embedding in a space with a Schauder basis over the same scalar field, with basis constant $c\le\lambda+\epsilon$ and asymptotic basis constant $c_a\le\lambda$.

For nonzero $E$, the [controlled rank-one identity expansion](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/basis-complementation/approximating-operators/controlled-rank-one-identity-expansion.md) gives the ordered series and the bound $\lambda(1+\delta_k)$ on the norm of each prefix operator, with $\delta_1=\epsilon/\lambda$. The coefficient space consists of scalar sequences for which the ordered series converges in $E$. Its vectors defining the series need not be linearly independent. The renorming uses the Minkowski functional of the disk that bounds the synthesis map and each individual partial sum. The inclusion of the image of this disk under the $k$th truncation in $\lambda(1+\delta_k)$ times the disk gives the sharp bounds.

## Articles

- [Sharp basis complementation](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/basis-complementation/README.md).
