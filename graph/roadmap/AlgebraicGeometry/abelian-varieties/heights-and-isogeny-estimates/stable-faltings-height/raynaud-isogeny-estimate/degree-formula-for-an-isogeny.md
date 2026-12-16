# Degree formula for an isogeny

Let $K$ be a number field with ring of integers $\mathcal{O}$. For an invertible $\mathcal{O}$-module
$\omega$ with a hermitian metric $\|\cdot\|_\sigma$ on $\omega \otimes_\sigma \mathbb{C}$ for each
embedding $\sigma \colon K \to \mathbb{C}$, its **Arakelov degree** is

$$\widehat{\deg}(\omega) = \log \# \bigl( \omega / s \mathcal{O} \bigr) - \sum_{\sigma \colon K \to
\mathbb{C}} \log \|s\|_\sigma$$

for any nonzero $s \in \omega$, which does not depend on $s$ by the product formula. For an
[abelian variety](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) $A$ of dimension
$g$ over $K$ with [Néron model](../../../neron-model.md) $\mathcal{A}$, let $\deg(\omega_{\mathcal{A}})$
be the Arakelov degree of $\omega_{\mathcal{A}} = \varepsilon^* \Omega^g_{\mathcal{A}/\mathcal{O}}$
with the metrics of the [stable Faltings height](../faltings-height.md).

1. (Raynaud, Proposition 1.4.1.) If $u_K \colon A \to B$ is an
   [isogeny](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md) of degree $d$ with
   [different](different-of-an-isogeny.md) $\mathcal{D}_u$, then

    $$\deg(\omega_{\mathcal{A}}) - \deg(\omega_{\mathcal{B}}) = \widehat{\deg}(\omega_u) =
    \widehat{\deg}(\mathcal{D}_u^{-1}) = - \frac{[K : \mathbb{Q}]}{2} \log d + \log \# (\mathcal{O} /
    \mathcal{D}_u),$$

    where $\omega_u = \omega_{\mathcal{A}} \otimes \omega_{\mathcal{B}}^{-1}$ has the quotient
    metrics.
2. If $A$ has [semistable reduction](../../../semistable-reduction-theorem.md) at every finite place of
   $K$, then $h_F(A) = \deg(\omega_{\mathcal{A}}) / [K : \mathbb{Q}]$.

For 1, the degree at the finite places of the section $1$ of $\mathcal{D}_u^{-1}$ is $\log \#
(\mathcal{O} / \mathcal{D}_u)$, and its archimedean contribution is $-\frac{[K:\mathbb{Q}]}{2} \log d$
by the [archimedean factor](archimedean-factor-of-the-different.md). For 2, the identity component
$\mathcal{A}^0$ of the Néron model is then a semi-abelian model of $A$ over $\mathcal{O}$, and
$\omega_{\mathcal{A}}$ depends only on a neighbourhood of the unit section, so the definition of
$h_F$ with $L = K$ and the model $\mathcal{A}^0$ gives $\deg(\omega_{\mathcal{A}}) / [K:\mathbb{Q}]$;
this is Raynaud's height $\operatorname{ht}(A)$. Scaling the metrics by a factor that depends only on
$g$ changes $\deg(\omega_{\mathcal{A}})$ and $\deg(\omega_{\mathcal{B}})$ by the same amount, so 1 holds
for every such normalization.

## Depends on

- [Different of an isogeny](different-of-an-isogeny.md)
- [Stable Faltings height](../faltings-height.md), for the metrics on $\omega_{\mathcal{A}}$ and for
  item 2
- [Néron model of an abelian variety](../../../neron-model.md)
- [Semistable reduction theorem for abelian varieties](../../../semistable-reduction-theorem.md), for
  semistable reduction and the semi-abelian identity component in item 2

## Proof depends on

- [Archimedean factor of the different of an isogeny](archimedean-factor-of-the-different.md)

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: Introduction, p. 199 (the height
  $\operatorname{ht}(A_K) = \deg(\omega_A) / [K:\mathbb{Q}]$ of an abelian variety with semistable
  Néron model); §1.4, p. 205 (the degree at finite distance and Proposition 1.4.1).
