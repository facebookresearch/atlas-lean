# The integral of a form along a singular cube

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Assume moreover the integration axiom for entire functions. By the description of top-degree forms on $R^k$, every $R$-valued $k$-form $\theta$
on $R^k$ is $\tilde\theta\cdot\mathrm{Vol}$ for a unique $\tilde\theta:R^k\to R$; define

$$
\int_{[0,1]\times\dots\times[0,1]}\theta:=\int_0^1\cdots\int_0^1\tilde\theta(t_1,\dots,t_k)\,dt_k\cdots dt_1
$$

by iterated scalar integrals. For a cubical $R$-valued $k$-form $\omega$ on a manifold $M$ and a
singular $k$-cube $g:R^k\to M$, the **integral of $\omega$ along $g$** is
$\int_g\omega:=\int_{[0,1]\times\dots\times[0,1]}g^*(\omega)$. Then
$\int_g f^*(\theta)=\int_{f\circ g}\theta$ for maps $f:M\to N$ of manifolds; for an infinitesimal
parallelepipedum, $\int_{[x_0,\dots,x_k]}\omega=\omega([x_0,\dots,x_k])$; and for
$a=[a_1,b_1]\times\dots\times[a_k,b_k]:R^k\to R^k$ and $\omega=g\cdot\mathrm{Vol}$,
$\int_a\omega=\int_{a_1}^{b_1}\cdots\int_{a_k}^{b_k}g(t_1,\dots,t_k)\,dt_k\cdots dt_1$.

## Depends on

- [Top-degree forms on open subsets of R^k](../combinatorial-differential-forms/forms-on-open-subsets-of-r-k.md)
- [Forms pulled back along an infinitesimal parallelepipedum are constant](../combinatorial-differential-forms/forms-on-infinitesimal-parallelepipeda.md)
- [Simplicial, whisker and cubical differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [The integration axiom for entire functions](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom-for-entire-functions.md)
- [Rules for scalar integrals of entire functions](../../synthetic-calculus-and-integration/the-integration-axiom/scalar-integrals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, "Higher surface integrals", (3.3.12)–(3.3.13), and Propositions 3.3.3 and
  3.3.4. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
