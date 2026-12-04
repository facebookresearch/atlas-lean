# The integration axiom

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom and equipped with a preorder $\leq$ compatible with its ring
structure. The **integration axiom** says: for every map
$f:[0,1]\to R$ there is a unique $g:[0,1]\to R$ with $g'=f$ and $g(0)=0$. One then defines

$$
\int_0^1f(t)\,dt:=g(1)\ \bigl(=g(1)-g(0)\bigr).
$$

The process $f\mapsto\int_0^1f(t)\,dt$ is then an $R$-linear map $R^{[0,1]}\to R$, and
$\int_0^1h'(t)\,dt=h(1)-h(0)$ for every $h:[0,1]\to R$.

## Depends on

- [Closed intervals of the line](closed-interval.md)
- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, the Integration Axiom, the definition of $\int_0^1$, its linearity and (13.3).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §II.2, Theorem 2.4 (v) (the
  integration axiom), and §IV.1, where it is recalled as valid in the models $\mathcal F$ and $\mathcal G$
  of Chapter III.
