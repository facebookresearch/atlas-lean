# Spectral resolution and measurable calculus on an arbitrary Hilbert space

Let $H$ be any complex Hilbert space and let $A$ be a self-adjoint operator on $H$. There is a unique projection-valued measure $P$ on the Borel subsets of $\mathbb R$ representing $A$. Its values are bounded orthogonal projections, $P(\varnothing)=0$, $P(\mathbb R)=I$, $P(E\cap F)=P(E)P(F)$, and disjoint countable unions are summed in the strong operator topology.

For $x\in H$, put $\mu_x(E)=\langle x,P(E)x\rangle$. This is a finite positive measure. The spectral integral has domain
$$D(A)=\left\{x:\int_{\mathbb R}t^2\,d\mu_x(t)<\infty\right\},\qquad A=\int_{\mathbb R}t\,dP(t).$$
Bounded complex Borel functions act by bounded operators through a unital star homomorphism. A real-valued Borel function $g$ defines a self-adjoint operator $g(A)$ with domain $\{x:\int |g|^2\,d\mu_x<\infty\}$. For a nonnegative $A$ this gives its nonnegative self-adjoint square root. No separability assumption is made here.

## Depends on

- [Densely defined operators and adjoints](densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures](projection-valued-measures.md)
- [Spectral integration](spectral-integration-against-a-pvm.md)

## Proof depends on

- [Separable unbounded multiplication](separable-unbounded-spectral-multiplication.md)
- [Hilbert direct sums of representations](../../not-yet-classified/hilbert-direct-sum/hilbert-direct-sum.md)

## Proof outline

Generate each separable reducing subspace under both $R=(A+iI)^{-1}$ and $R^*$, choose a maximal orthogonal family, apply the separable multiplication statement and glue its spectral projections. A subspace invariant under $R$ alone does not supply this reduction. The reducing-subspace construction and gluing are included in this statement’s proof.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
