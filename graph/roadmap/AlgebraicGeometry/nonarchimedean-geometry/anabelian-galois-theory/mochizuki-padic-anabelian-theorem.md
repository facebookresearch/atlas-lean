# Mochizuki's $p$-adic Hom-version anabelian theorem

For any sub-$p$-adic field $k$, smooth $k$-variety $X$, and smooth hyperbolic curve $Y/k$, dominant $k$-morphisms $X \to Y$ correspond bijectively to open continuous $G_k$-equivariant outer homomorphisms $\pi_1^{\mathrm{\acute{e}t}}(X) \to \pi_1^{(p)}(Y)$.

Let $p$ be a prime and let $k$ be a **sub-$p$-adic field**, meaning a subfield of a finitely generated field extension of $\mathbb{Q}_p$ (in particular, every number field, every finitely generated field of characteristic $0$, and every finite extension of $\mathbb{Q}_p$). Let $X$ be a smooth geometrically connected variety over $k$ and let $Y$ be a smooth geometrically connected hyperbolic curve over $k$. Let $\Delta_Y^{(p)}$ be the maximal pro-$p$ quotient of $\pi_1^{\mathrm{\acute{e}t}}(Y_{\bar{k}})$, and set $\Pi_Y^{(p)} = \pi_1^{\mathrm{\acute{e}t}}(Y) / \ker(\Delta_Y \twoheadrightarrow \Delta_Y^{(p)})$.

**Theorem (Mochizuki).** The natural functorial map

$$\operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \xrightarrow{\;\sim\;} \operatorname{Hom}_{G_k}^{\mathrm{open,out}}\bigl(\pi_1^{\mathrm{\acute{e}t}}(X),\; \Pi_Y^{(p)}\bigr)$$

(and likewise with $\pi_1^{\mathrm{\acute{e}t}}(Y)$ in place of $\Pi_Y^{(p)}$) is a bijection. In particular, Grothendieck's Hom- and Isom-conjectures hold for all smooth (proper or affine) hyperbolic curves over every sub-$p$-adic field.

## Depends on

- [Homotopy exact sequence for the étale fundamental group](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](hyperbolic-curves-and-isomorphism-conjecture.md)

## Proof depends on

- [Homotopy exact sequence for the étale fundamental group](homotopy-exact-sequence-for-etale-fundamental-group.md)

## Expansion

Expand into: (1) reduction from sub-$p$-adic $k$ to $p$-adic local fields and from general smooth $X$ to hyperbolic curves; (2) $p$-adic Hodge–Tate theory for $H^1(Y_{\bar{k}}, \mathbb{Q}_p(1))$ recovering the Hodge–Tate decomposition and canonical differential bundle $\omega_Y$ from the pro-$p$ $G_k$-action; (3) reconstruction of the projective embedding via $H^0(Y, \omega_Y^{\otimes m})$ using Faltings's $p$-adic Hodge theory on finite étale covers; and (4) proof of the Hom-version bijection in Theorem A and Corollary 19.2.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem A (pp. 320–321) and Corollary 19.2 (pp. 418–420).
