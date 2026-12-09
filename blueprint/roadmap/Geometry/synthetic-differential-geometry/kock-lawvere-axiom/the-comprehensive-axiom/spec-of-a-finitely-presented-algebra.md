# Finitely presented algebras and their spectra

Let $k$ be a commutative ring (in $\mathbf{Set}$), let $\mathcal E$ be a category with finite limits,
and let $C$ be a commutative $k$-algebra object of $\mathcal E$: a commutative ring object together
with a unital ring map $k\to\operatorname{Hom}_{\mathcal E}(1,C)$ specifying the scalar constants. A
**finitely presented $k$-algebra** is a $k$-algebra of the form

$$
B=k[X_1,\dots,X_n]/(f_1,\dots,f_m)
$$

with $f_1,\dots,f_m$ polynomials with coefficients in $k$. The **spectrum** of this presentation in
$C$ is the subobject

$$
\operatorname{Spec}_C(B)=\{(c_1,\dots,c_n)\in C^n\mid f_1(c)=\dots=f_m(c)=0\}\rightarrowtail C^n,
$$

the equalizer of the polynomial morphism $(f_1,\dots,f_m):C^n\to C^m$ and the zero morphism. For
example, $\operatorname{Spec}_C(k[X])=C$, $\operatorname{Spec}_C(k[X]/(X^2))=\{c\in C\mid c^2=0\}$,
which is the object $D$ when $C=R$, and $\operatorname{Spec}_C(k[X,Y]/(X^2+Y^2-1))$ is the unit
circle in $C\times C$.

On the category $\mathbf{FP}_k$ of finitely presented $k$-algebras, $\operatorname{Spec}_C$ extends
to a functor $\mathbf{FP}_k^{\mathrm{op}}\to\mathcal E$ that preserves finite limits and sends $k[X]$
to $C$; taking the $k$-algebra structure of $C$ into account, these properties determine it up to
unique isomorphism. If $\mathcal E$ is cartesian closed, then
$\operatorname{Spec}_{C^X}(B)\cong(\operatorname{Spec}_C B)^X$ for every object $X$, where $C^X$ carries
the pointwise $k$-algebra structure. For a commutative $k$-algebra object $R$, an object of the form
$\operatorname{Spec}_R(B)$ is called an **affine scheme** (relative to $R$).

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [Categories with finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, (12.1), the examples (i)–(iii) and (i′)–(iii′), the functor
  $\operatorname{Spec}_C$ and $\operatorname{Spec}_{R^X}(B)=(\operatorname{Spec}_R(B))^X$, and the definition of
  affine schemes before Theorem 12.2; Appendix A, Theorem A.1 (existence and uniqueness of the
  finite-limit-preserving extension). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
