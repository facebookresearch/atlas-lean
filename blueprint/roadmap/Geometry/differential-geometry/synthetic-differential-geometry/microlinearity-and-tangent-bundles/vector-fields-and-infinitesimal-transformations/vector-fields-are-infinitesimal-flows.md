# Additivity of the infinitesimal flow of a vector field

Let $\mathcal E$ be a cartesian closed category with finite limits, let $R$ be a
commutative ring object, and let $M$ be infinitesimally linear.
For every vector field $X:M\times D\to M$, the identity

$$
X(X(m,d_1),d_2)=X(m,d_1+d_2)
$$

holds for every $m\in M$ and $(d_1,d_2)\in D(2)$.
It is an equality of morphisms $M\times D(2)\to M$, so it holds at every stage.
The domain $D(2)$ is essential: its equations imply $d_1+d_2\in D$; the assertion
is not a flow law on all of $D\times D$ or on all of $R\times R$.

## Proof sketch

The two sides have the same restrictions to both coordinate axes of $D(2)$.
Their equality follows from the uniqueness part of infinitesimal linearity.

## Depends on

- [Vector field](vector-field.md)
- [Infinitesimally linear object](../infinitesimally-linear-and-microlinear-objects/infinitesimally-linear-object.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition I.8.1,
  equation (8.4).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
