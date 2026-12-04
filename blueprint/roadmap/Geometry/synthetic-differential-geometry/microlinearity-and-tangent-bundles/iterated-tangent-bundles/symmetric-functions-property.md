# The symmetric functions property

Let $\mathcal E$ be a cartesian closed category with finite limits, and let $R$ be a commutative ring
object containing $\mathbb Q$. An object $M$ has the **symmetric functions property** if for every
$n\geq1$ and every map $\tau:D^n\to M$ that is symmetric, invariant under every permutation of the
$n$ coordinates, there is a unique map $t:D_n\to M$ with

$$
\tau(d_1,\dots,d_n)=t(d_1+\dots+d_n)\qquad\text{for all }(d_1,\dots,d_n)\in D^n ,
$$

where $D_n=\{x\in R\mid x^{n+1}=0\}$ contains every sum of $n$ elements of $D$.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.4, Exercise 4.4 and (4.5). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
