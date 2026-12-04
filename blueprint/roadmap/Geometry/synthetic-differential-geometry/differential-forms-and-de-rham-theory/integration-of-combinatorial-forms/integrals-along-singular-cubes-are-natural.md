# Naturality of integrals along singular cubes and integrals over rectangles

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Assume moreover the integration axiom for entire functions.
1. For a map $f:M\to N$ of manifolds, a cubical $R$-valued $k$-form $\theta$ on $N$ and a singular
   $k$-cube $g$ in $M$, $\int_gf^*(\theta)=\int_{f\circ g}\theta$.
2. For $a_i,b_i\in R$, the map $a=[a_1,b_1]\times\dots\times[a_k,b_k]:R^k\to R^k$ and a form
   $\omega=g\cdot\mathrm{Vol}$ on $R^k$,
   $$
   \int_a\omega=\int_{a_1}^{b_1}\cdots\int_{a_k}^{b_k}g(t_1,\dots,t_k)\,dt_k\cdots dt_1 .
   $$

## Depends on

- [The integral of a form along a singular cube](integral-of-a-form-over-a-singular-cube.md)
- [Pullbacks of combinatorial forms](../combinatorial-differential-forms/pullbacks-of-combinatorial-forms.md)
- [The volume form on R^k](../combinatorial-differential-forms/volume-form.md)
- [The product of a combinatorial form with a function](../combinatorial-differential-forms/product-of-a-form-with-a-function.md)
- [Singular cubes and their boundary](../combinatorial-differential-forms/singular-cubes.md)
- [Rules for scalar integrals of entire functions](../../synthetic-calculus-and-integration/the-integration-axiom/scalar-integrals.md)

## Proof depends on

- [The pullback of the volume form is the Jacobian times the volume form](../combinatorial-differential-forms/jacobian-of-the-volume-form.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, (3.3.12) with the argument following (3.3.13), and Proposition 3.3.4. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
