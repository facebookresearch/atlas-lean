# The Mayer–Vietoris sequence

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom.
Let $M=U\cup V$ with $U$ and $V$ étale subobjects of $M$ in the sense of Moerdijk and Reyes (§IV.1):
every $\varphi:D^q\to M$ with $\varphi(0)\in U$ has its image in $U$, and likewise for $V$. Suppose that
$\{U,V\}$ has a subordinate partition of unity: maps $\rho_U,\rho_V:M\to R$ with
$\rho_U(x)+\rho_V(x)=1$ and, for every $x\in M$, $x\in U$ or $\rho_U(x)=0$, and $x\in V$ or
$\rho_V(x)=0$. Then the sequence

$$
0\to\Lambda^q(M)\to\Lambda^q(U)\oplus\Lambda^q(V)\to\Lambda^q(U\cap V)\to0,\qquad
\omega\mapsto(i_U^*\omega,i_V^*\omega),\quad(\mu,\nu)\mapsto i_{U\cap V}^*\nu-i_{U\cap V}^*\mu,
$$

is exact, and it induces a long exact sequence

$$
\cdots\to H^q(M)\to H^q(U)\oplus H^q(V)\to H^q(U\cap V)\xrightarrow{d^*}H^{q+1}(M)\to\cdots,
$$

whose connecting map is $d^*[\omega]=[-d(\rho_V\cdot\omega)]$ on $U$ and $[d(\rho_U\cdot\omega)]$ on $V$.

Here $\rho\cdot\mu$ is the product with a function, extended by zero: for an object $X$, an étale
subobject $W\subseteq X$, a map $\rho:X\to R$ with $x\in W$ or $\rho(x)=0$ for every $x\in X$, and a $q$-form
$\mu$ on $W$, the $q$-form $\rho\cdot\mu$ on $X$ is given by $(\rho\cdot\mu)(\varphi)=\rho(\varphi(0))\cdot\mu(\varphi)$ if
$\varphi(0)\in W$ and $0$ if $\rho(\varphi(0))=0$; it is well defined because $W$ is étale. The connecting map
uses it with $X=U$, $W=U\cap V$ and $\rho=\rho_V|_U$, and with $X=V$, $W=U\cap V$ and $\rho=\rho_U|_V$.

## Depends on

- [The de Rham complex of an object](de-rham-complex.md)
- [The de Rham complex is a contravariantly functorial cochain complex](de-rham-complex-is-functorial.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, étale subobjects, the definition of a subordinate partition of unity, Proposition 1.5
  with the product $\rho_U\cdot\mu$ defined in its proof, and Corollary 1.6. Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
