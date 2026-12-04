# Flows

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$M$ an object. A **flow** on $M$ (of the additive group of $R$) is a map $F:M\times R\to M$ with

$$
F(m,0)=m\qquad\text{and}\qquad F\bigl(F(m,r_1),r_2\bigr)=F(m,r_1+r_2)\qquad(r_1,r_2\in R).
$$

Its restriction to $M\times D$ is a vector field on $M$. Conversely, for infinitesimally linear $M$
every vector field $X:M\times D\to M$ satisfies the infinitesimal form
$X(X(m,d_1),d_2)=X(m,d_1+d_2)$ of the flow equation for $(d_1,d_2)\in D(2)$, which is why a vector
field is called an infinitesimal flow.

## Depends on

- [Vector field](../vector-fields-and-infinitesimal-transformations/vector-field.md)
- [Additivity of the infinitesimal flow of a vector field](../vector-fields-and-infinitesimal-transformations/vector-fields-are-infinitesimal-flows.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.8, (8.5) and the remark preceding it on Proposition 8.1. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
