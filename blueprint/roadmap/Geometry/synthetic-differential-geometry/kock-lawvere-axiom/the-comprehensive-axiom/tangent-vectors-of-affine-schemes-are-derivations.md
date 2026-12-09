# Tangent vectors of affine schemes are derivations

Let $k$ be a commutative ring, let $\mathcal E$ be a cartesian closed category with finite limits,
and let $R$ be a commutative $k$-algebra object satisfying the comprehensive axiom; write
$R[\epsilon]$ for the $R$-algebra of dual numbers. For every affine scheme
$M=\operatorname{Spec}_R(B)$ there is an isomorphism

$$
M^D\;\cong\;\operatorname{hom}_{R\text{-}\mathrm{Alg}}\bigl(R^M,R[\epsilon]\bigr),
$$

obtained from the case $X=D$ of the isomorphism $M^X\cong\operatorname{hom}_{R\text{-}\mathrm{Alg}}(R^M,R^X)$
and the isomorphism $R^D\cong R[\epsilon]$ given by the Kock–Lawvere axiom; here $M^D$ is the tangent
bundle of $M$. Consequently, for a point $m$ of $M$, the tangent space $T_mM$ corresponds bijectively
to the object of $R$-derivations $R^M\to R$ relative to the $R$-algebra map $\mathrm{ev}_m:R^M\to R$,
that is, to the $R$-linear maps $\delta:R^M\to R$ with
$\delta(fg)=\delta(f)\,g(m)+f(m)\,\delta(g)$.

## Depends on

- [The comprehensive axiom](comprehensive-axiom.md)
- [Finitely presented algebras and their spectra](spec-of-a-finitely-presented-algebra.md)
- [The comprehensive axiom implies the general Kock–Lawvere axiom](comprehensive-axiom-implies-general-kock-lawvere.md)
- [Under the axiom, R^D is the algebra of dual numbers](../the-kock-lawvere-axiom/dual-numbers-and-the-kock-lawvere-axiom.md)
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md)

## Proof depends on

- [Maps into an affine scheme are determined by their action on functions](affine-schemes-are-determined-by-functions.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, Corollary 12.4, its proof and (12.5); §I.1, Corollary 1.2, for
  $R^D\cong R[\epsilon]$. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
