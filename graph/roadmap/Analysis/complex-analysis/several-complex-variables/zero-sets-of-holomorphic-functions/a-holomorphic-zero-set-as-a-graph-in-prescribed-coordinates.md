# A holomorphic zero set as a graph in prescribed coordinates

Let $U\subseteq\mathbb C^n\times\mathbb C^m$ be open, and write its coordinates as $(z,w)$. Suppose $F:U\to\mathbb C^m$ is holomorphic, $F(a,b)=0$, and the matrix of the partial derivative in the $w$ variables,

$$D_wF(a,b)=\left(\frac{\partial F_j}{\partial w_k}(a,b)\right)_{1\le j,k\le m},$$

is invertible. There are open neighborhoods $V$ of $a$ and $W$ of $b$, with $V\times W\subseteq U$, and a holomorphic $g:V\to W$ such that $g(a)=b$ and

$$F(z,w)=0\quad\Longleftrightarrow\quad w=g(z)\qquad ((z,w)\in V\times W).$$

Thus uniqueness is among $w$ in the chosen neighborhood $W$ for each $z\in V$; it is not uniqueness on the entire fiber in $U$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take derivatives over $\mathbb C$. The $w$ block is the derivative restricted to directions $(0,h)$; invertibility means it is a complex-linear isomorphism from $\mathbb C^m$ to $\mathbb C^m$.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): the neighborhoods in the conclusion are in the two specified factors, without changing the parameter coordinates.

## Proof depends on

- [Cont Diff On of differentiable On of is Open](../holomorphic-functions-of-several-variables-are-a/cont-diff-on-of-differentiable-on-of-is.md): holomorphy gives continuous differentiability locally, also after restriction to real scalars. An invertible complex-linear block remains invertible as a real-linear map.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): apply the real implicit function theorem to obtain the unique local graph. Shrink the product if necessary so the $w$ block is invertible along the graph. At every point of $V$ the real derivative of $g$ is $-(D_wF)^{-1}D_zF$ evaluated at the graph point. This map is complex-linear, so the same derivative makes $g$ holomorphic on $V$.

## Related topics

- [Surjective differential gives a submersion between finite-dimensional manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/submersion-at-of-surjective-mfderiv.md): a submersion is a projection in suitable charts. The assertion here instead solves for the specified $w$ variables and keeps $z$ as parameter.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=32), v4.5 (December 9, 2026), §1.3, Theorem 1.3.8, printed p. 32. The theorem is stated there; its proof is posed as an exercise in Exercise 1.3.5, p. 32, with the hint to use the real implicit function theorem and then check holomorphy.
- Pinned Mathlib: [base value and local graph equivalence for an implicit function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L66-L81), [regularity of the implicit function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L89-L99), and [passing from a real derivative to a complex-linear one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean#L87-L90).
