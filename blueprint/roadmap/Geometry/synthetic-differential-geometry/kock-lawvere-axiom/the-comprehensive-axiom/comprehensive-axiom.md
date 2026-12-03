# The comprehensive axiom

Let $k$ be a commutative ring, let $\mathcal E$ be a cartesian closed category with finite limits,
and let $R$ be a commutative $k$-algebra object of $\mathcal E$. For an object $M$, the exponential
$R^M$ is an $R$-algebra under the pointwise operations; for $R$-algebra objects $A$ and $C$, the
object $\operatorname{hom}_{R\text{-}\mathrm{Alg}}(A,C)\rightarrowtail C^A$ of $R$-algebra maps is cut
out of $C^A$ by the equations expressing that a map preserves addition, multiplication, unit and
the action of $R$.

For a finitely presented $k$-algebra $B$ and an $R$-algebra object $C$ there is a canonical morphism

$$
\Theta_{B,C}:\operatorname{hom}_{R\text{-}\mathrm{Alg}}\bigl(R^{\operatorname{Spec}_R(B)},C\bigr)
\longrightarrow\operatorname{Spec}_C(B),
$$

natural in $B$, which for $B=k[X]$, where $\operatorname{Spec}_R(B)=R$ and
$\operatorname{Spec}_C(B)=C$, is evaluation at $\mathrm{id}_R\in R^R$; this case determines it.

**Axiom $2_k$ (the comprehensive axiom).** For every finitely presented $k$-algebra $B$ and every
$R$-algebra object $C$ in $\mathcal E$, the canonical morphism $\Theta_{B,C}$ is an isomorphism.

## Depends on

- [Finitely presented algebras and their spectra](spec-of-a-finitely-presented-algebra.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, Axiom 2$_k$, (12.2) and (12.3); Appendix A, (A.1) and Theorem A.1.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
