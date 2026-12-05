# The homotopy formula for differential forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom and,
with a preorder compatible with its ring structure, the integration axiom; write $I=[0,1]$.
Let $F:I\times M\to N$ be a homotopy from $F_0$ to $F_1$, where $F_t=F(t,-)$. Then for each $n$ there is
an $R$-linear map $K_n:\Lambda^n(N)\to\Lambda^{n-1}(M)$ such that, for every $n$-form $\omega$ on $N$,

$$
F_1^*(\omega)-F_0^*(\omega)=K_{n+1}(d\omega)+d\bigl(K_n(\omega)\bigr);
$$

explicitly, for $\gamma\in M^{D^{n-1}}$,
$K_n(\omega)(\gamma)=\int_0^1\omega\bigl((h_1,\dots,h_n)\mapsto F_{t+h_1}(\gamma(h_2,\dots,h_n))\bigr)\,dt$.

## Depends on

- [The de Rham complex of an object](de-rham-complex.md)
- [The de Rham complex is a contravariantly functorial cochain complex](de-rham-complex-is-functorial.md)
- [The integration axiom](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom.md)
- [Closed intervals of the line](../../synthetic-calculus-and-integration/the-integration-axiom/closed-interval.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, Theorem 1.3 and its proof (given there for $n=2$). Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
