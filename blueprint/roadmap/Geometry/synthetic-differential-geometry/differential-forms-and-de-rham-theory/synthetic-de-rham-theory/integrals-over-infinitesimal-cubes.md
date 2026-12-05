# Integrals of forms over infinitesimal cubes

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom and,
with a preorder compatible with its ring structure, the integration axiom; write $I=[0,1]$.
Let $M$ be an object with property (E), $(\gamma,h_1,\dots,h_n)$ an infinitesimal $n$-cube on $M$, and
$\sigma=\gamma\circ\varphi:I^n\to M$ with $\varphi(t_1,\dots,t_n)=(h_1t_1,\dots,h_nt_n)$. Then, for every
$n$-form $\omega$ on $M$,

$$
\int_\sigma\omega=\int_{(\gamma,h_1,\dots,h_n)}\omega=h_1\cdots h_n\cdot\omega(\gamma).
$$

## Depends on

- [The current of a singular cube](../currents-and-stokes-theorem/singular-cube-current.md)
- [Property (E)](property-e.md)
- [The de Rham complex of an object](de-rham-complex.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, 1.8, the Proposition and its proof. Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
