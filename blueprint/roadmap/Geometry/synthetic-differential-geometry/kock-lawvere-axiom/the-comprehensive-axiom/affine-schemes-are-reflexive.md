# Affine schemes are reflexive

Let $k$ be a commutative ring, let $\mathcal E$ be a cartesian closed category with finite limits,
and let $R$ be a commutative $k$-algebra object satisfying the comprehensive axiom. Then every affine
scheme $M=\operatorname{Spec}_R(B)$ is **reflexive** relative to $R$: the canonical morphism into
its double dual

$$
M\longrightarrow\operatorname{hom}_{R\text{-}\mathrm{Alg}}\bigl(R^M,R\bigr),\qquad
m\longmapsto\mathrm{ev}_m,
$$

which sends a point to evaluation at that point, is an isomorphism.

## Depends on

- [The comprehensive axiom](comprehensive-axiom.md)
- [Finitely presented algebras and their spectra](spec-of-a-finitely-presented-algebra.md)

## Proof depends on

- [Maps into an affine scheme are determined by their action on functions](affine-schemes-are-determined-by-functions.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, Corollary 12.3 (the case $X=1$ of Theorem 12.2). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
