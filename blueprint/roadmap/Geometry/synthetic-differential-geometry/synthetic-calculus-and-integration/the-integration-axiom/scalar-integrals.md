# Rules for scalar integrals of entire functions

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object satisfying the Kock–Lawvere
axiom and the integration axiom for entire functions. Then for every map $f:R\to R$:

1. for fixed $a\in R$, the map $b\mapsto\int_a^bf$ is an anti-derivative of $f$ (fundamental theorem
   of calculus, part 1);
2. $\int_a^cf=\int_a^bf+\int_b^cf$ for all $a,b,c\in R$;
3. $\int_a^b(f\circ g)\cdot g'=\int_{g(a)}^{g(b)}f$ for every map $g:R\to R$ and all $a,b\in R$.

Moreover, maps $f,g:R^k\to R$ with $f(0)=g(0)$ and $\partial f/\partial x_i=\partial g/\partial x_i$
for all $i=1,\dots,k$ are equal.

## Depends on

- [The integration axiom for entire functions](integration-axiom-for-entire-functions.md)

## Proof depends on

- [Rules of differentiation](../../kock-lawvere-axiom/the-kock-lawvere-axiom/rules-of-differentiation.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, the statements following the Integration Axiom, (3.3.1) and
  (3.3.2). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf)
