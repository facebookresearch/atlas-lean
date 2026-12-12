# Effective fpqc descent for quasi-affine morphisms

Every descent datum of quasi-affine morphisms $(V_i \to X_i, \varphi_{ij})$ relative to an fpqc covering $\{X_i \to S\}_{i \in I}$ of a scheme $S$ is effective, and the descended morphism $V \to S$ is quasi-affine.

Let $S$ be a scheme and let $\{X_i \to S\}_{i \in I}$ be an fpqc covering. Let $(V_i / X_i, \varphi_{ij})$ be a descent datum of schemes relative to $\{X_i \to S\}$.

**Theorem (Effective fpqc descent for quasi-affine morphisms).** If every morphism $\pi_i \colon V_i \to X_i$ is quasi-affine, then the descent datum $(V_i / X_i, \varphi_{ij})$ is effective, and the descended morphism $V \to S$ is quasi-affine.

In the affine reduction $\operatorname{Spec}(A) \to \operatorname{Spec}(R)$, quasi-affineness of $\pi \colon V \to X$ means that the canonical morphism $V \to W = \underline{\operatorname{Spec}}_X(\pi_* \mathcal{O}_V)$ is a quasi-compact open immersion. By flat base change, the descent datum on $V$ induces a descent datum on the affine scheme $W \to X$, which descends to an affine scheme $W_0 \to S$ by effective fpqc descent for affine morphisms. Because the open subscheme $V \subset W$ is invariant under the descent isomorphism and a flat surjective morphism of affine schemes is a quotient map on underlying topological spaces, $V$ descends to a quasi-compact open subscheme $V_0 \subset W_0$, which is quasi-affine over $S$.

## Depends on

- [Effective fpqc descent for affine morphisms](effective-fpqc-descent-for-affine-morphisms.md)
- [Fpqc descent of affine and quasi-affine morphism properties](fpqc-descent-of-affine-and-quasi-affine-properties.md)

## Proof depends on

- [Effective fpqc descent for affine morphisms](effective-fpqc-descent-for-affine-morphisms.md)
- [Fpqc descent of affine and quasi-affine morphism properties](fpqc-descent-of-affine-and-quasi-affine-properties.md)
- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0247](https://stacks.math.columbia.edu/tag/0247)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Theorem 4.33, pp. 90–91.
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Lecture Notes in Math. 224, Springer, 1971, Exposé VIII, Proposition 7.9.
