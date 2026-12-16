# Archimedean factor of the different of an isogeny

Let $K$ be a number field and $u_K \colon A \to B$ an [isogeny](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md)
of degree $d$ between [abelian varieties](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
of dimension $g$ over $K$, with [different](different-of-an-isogeny.md) $\mathcal{D}_u$ and
$\omega_u = \omega_{\mathcal{A}} \otimes \omega_{\mathcal{B}}^{-1} = \mathcal{D}_u^{-1}$. For an
embedding $\sigma \colon K \to \mathbb{C}$, $\omega_{\mathcal{A}} \otimes_\sigma \mathbb{C} =
H^0(A_\sigma, \Omega^g)$; give it the metric of the [stable Faltings height](../faltings-height.md),

$$\|s\|_\sigma^2 = \frac{1}{2^g} \int_{A_\sigma(\mathbb{C})} \left| s \wedge \bar s \right|,$$

give $\omega_{\mathcal{B}} \otimes_\sigma \mathbb{C}$ the same metric, and give $\omega_u$ the
quotient metric. Then for every embedding $\sigma$ and every nonzero $s \in H^0(B_\sigma, \Omega^g)$,

$$\|u_\sigma^* s\|_\sigma^2 = d\, \|s\|_\sigma^2 ,$$

that is, the section $1$ of $\omega_u = \mathcal{D}_u^{-1}$ has $\|1\|_\sigma = d^{1/2}$. Hence

$$- \sum_{\sigma \colon K \to \mathbb{C}} \log \|1\|_\sigma = - \frac{[K : \mathbb{Q}]}{2} \log d .$$

The same holds when both metrics are scaled by a factor that depends only on $g$, as for the Haar
measure Raynaud uses.

The map $u_\sigma \colon A_\sigma(\mathbb{C}) \to B_\sigma(\mathbb{C})$ is a covering of degree $d$,
so $\int_{A_\sigma(\mathbb{C})} \lvert u_\sigma^* s \wedge \overline{u_\sigma^* s} \rvert = d
\int_{B_\sigma(\mathbb{C})} \lvert s \wedge \bar s \rvert$. Raynaud writes the result by places of
$K$: $\|1\|_v = d$ at a complex place and $\|1\|_v = d^{1/2}$ at a real place, with $\sum_{v \mid
\infty} \log \|1\|_v = \frac{[K:\mathbb{Q}]}{2} \log d$.

## Depends on

- [Different of an isogeny](different-of-an-isogeny.md), for $\omega_u$ and its section $1$
- [Stable Faltings height](../faltings-height.md), for the metrics on $\omega_{\mathcal{A}}$
- [Isogenies of abelian schemes](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the degree $d$

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: §1.4, pp. 204–205 (the metric "différence" on
  $\omega_u$, $\langle 1, 1 \rangle_\tau = d$, the absolute values at the infinite places and their
  contribution $-\log(d) [K:\mathbb{Q}]/2$ to the Arakelov degree).
