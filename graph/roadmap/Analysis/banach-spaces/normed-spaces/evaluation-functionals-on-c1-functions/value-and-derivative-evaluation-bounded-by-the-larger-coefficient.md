# Value-and-derivative evaluation is bounded by the larger coefficient

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, fix $a\in[0,1]$ and scalars $A,B\in\mathbb K$, and give $C^1([0,1])$ the norm $N(f)=\|f\|_\infty+\|f'\|_\infty$, with one-sided derivatives at the endpoints. For every $f\in C^1([0,1])$,

$$
|Af(a)+Bf'(a)|\le\max(|A|,|B|)\,N(f).
$$

The constant function $1$ has $N(1)=1$ and gives the value $A$. Hence, when $|A|\ge|B|$, equality holds at $f=1$. For $A=B=0$ both sides are $0$ for every $f$.

## Depends on

- $C^1([0,1])$ with the norm $\|f\|_\infty+\|f'\|_\infty$ (one-sided derivatives at the endpoints).
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Supremum norm of a continuous map on a compact space](../two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md): the uniform norm $\|g\|_\infty$ of a continuous function on $[0,1]$.

## Proof depends on

- [The axioms of an absolute value](../../../normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md): the triangle inequality and multiplicativity of $|\cdot|$.
- [The linear part is the derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): the constant function $1$ has derivative $0$ (zero linear part).

## Expansion

- Formalize the bound and its equality case, derived here.

## Sources

- Derived here.
