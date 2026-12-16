# Raynaud's bound for the degree under isogeny

Let $K$ be a number field and $u_K \colon A \to B$ an
[isogeny](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md) of degree $d$ between
[abelian varieties](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $K$, with
Néron models $\mathcal{A}$ and $\mathcal{B}$, and let $\deg(\omega_{\mathcal{A}})$ and
$\deg(\omega_{\mathcal{B}})$ be as in the [degree formula](degree-formula-for-an-isogeny.md).

1. $\displaystyle \lvert \deg(\omega_{\mathcal{A}}) - \deg(\omega_{\mathcal{B}}) \rvert \le
   \frac{[K:\mathbb{Q}]}{2} \log d$.
2. If $d = p^n$ with $p$ prime, then $\deg(\omega_{\mathcal{A}}) - \deg(\omega_{\mathcal{B}}) =
   \frac{m}{2} \log p$ for an integer $m$ with $\lvert m \rvert \le [K:\mathbb{Q}]\, n$.

By the degree formula, $\deg(\omega_{\mathcal{A}}) - \deg(\omega_{\mathcal{B}}) =
-\frac{[K:\mathbb{Q}]}{2} \log d + \log \operatorname{N}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u)$. The
[product of the differents](different-times-dual-different.md) gives $\mathcal{D}_u \supseteq (d)$,
so $\operatorname{N}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u)$ divides $d^{[K:\mathbb{Q}]}$ and $0 \le
\log \operatorname{N}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u) \le [K:\mathbb{Q}] \log d$, which gives 1.
If $d = p^n$, then $\operatorname{N}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u) = p^h$ with $0 \le h \le
[K:\mathbb{Q}]\, n$, and 2 holds with $m = 2h - [K:\mathbb{Q}]\, n$.

## Depends on

- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), for $\deg(\omega_{\mathcal{A}})$
- [Isogenies of abelian schemes](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the degree $d$

## Proof depends on

- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), item 1
- [Different of an isogeny and of its dual](different-times-dual-different.md), for $\mathcal{D}_u
  \supseteq (d)$
- [Norm of an ideal dividing an integer](norm-of-an-ideal-dividing-an-integer.md), for the bounds on
  $\log \operatorname{N}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u)$ and $m = 2h - [K:\mathbb{Q}]\, n$

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: Corollaire 2.1.4, p. 207, and its proof,
  pp. 207–208.
