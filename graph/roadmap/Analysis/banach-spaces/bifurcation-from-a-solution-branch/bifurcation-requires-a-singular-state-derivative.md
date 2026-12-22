# Bifurcation requires a singular state derivative

Let $F:X\times\mathbb R\to Y$ be a smooth map with $X,Y$ real Banach spaces. Let $b:I\to X$ be a smooth branch of zeros on an open interval $I$. If $\mu_*\in I$ is a bifurcation point from $b$, the partial derivative in the state variable,

$$
D_x F(b(\mu_*),\mu_*):X\longrightarrow Y,
$$

is not a bounded linear isomorphism. The parameter is held fixed when taking this derivative.

Indeed, an invertible state derivative would make the zeros in a neighborhood of $(b(\mu_*),\mu_*)$ a single graph over the parameter by the implicit function theorem. By continuity of $b$, for every sufficiently close $\mu$ that graph must take the value $b(\mu)$. Zeros off the branch therefore cannot converge to the indicated point.

## Depends on

- [Bifurcation point of a parametrized zero set](bifurcation-point-of-a-parametrized-zero-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [If F(0, p₀) = 0, the range equation near it holds exactly on graph W](../../partial-differential-equations/lyapunov-schmidt-reduction-for-turing-pattern-br/eventually-ls-range-map-eq-zero-iff.md): translate the base state to zero. If the state derivative is invertible, take the entire state and target spaces as the complementary domain and range, with zero kernel and cokernel. The range projection is then the identity, so the graph describes every nearby zero. Continuity puts the given branch in this neighborhood, and uniqueness identifies it with the graph.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=22), §13.4, (13.33)–(13.34) and the paragraph above Example 13.24, printed p. 399; Theorem 13.22, p. 398.
- [Local description of an entire level set in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L78-L81). With the parameter as first coordinate and the state as second, local graph uniqueness applies without a preassigned solution branch.

## Related topics

- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the graph page gives local uniqueness for Euclidean spaces, not for general Banach spaces.
