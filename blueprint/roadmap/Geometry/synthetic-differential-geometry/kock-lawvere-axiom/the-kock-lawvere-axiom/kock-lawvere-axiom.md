# The Kock–Lawvere axiom

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a commutative ring
object, and let $D\hookrightarrow R$ be its first-order infinitesimal object. Define

$$
\alpha:R\times R\longrightarrow R^D,
\qquad \alpha(a,b)(d)=a+d\,b,
$$

as the exponential transpose of $((a,b),d)\mapsto a+d\,b$. The **Kock–Lawvere axiom**
(Axiom 1) says that this specific morphism $\alpha$ is an isomorphism.

Equivalently, for every parameter object $T$ and every morphism $F:T\times D\to R$, there
are unique $a,b:T\to R$ such that

$$
F(t,d)=a(t)+d\,b(t).
$$

This equality is an equality of morphisms $T\times D\to R$, hence is preserved under every
change of parameter object; $a(t)=F(t,0_D)$. Quantification over global points alone would be a
different, weaker assertion. The parameterized formulation also makes sense in a cartesian
category with finite limits without assuming cartesian closure.

Under the axiom, the constant-part and slope morphisms are
$\beta=\operatorname{pr}_1\circ\alpha^{-1}$ and
$\gamma=\operatorname{pr}_2\circ\alpha^{-1}:R^D\to R$; $\beta$ is evaluation at $0_D$.
In particular, equality $d\,b_1=d\,b_2$ for all infinitesimals, uniformly in parameters, implies
$b_1=b_2$.

## Depends on

- [First-order infinitesimals](first-order-infinitesimals.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, Axiom 1 and (1.1), (1.3); §II.5, Proposition 5.1,
  (5.3)–(5.4), and Exercises 5.1–5.2 for parameters and cancellation.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
