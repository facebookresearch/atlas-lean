# Duality invariance of the degree of an abelian variety

Let $K$ be a number field with ring of integers $\mathcal{O}$, $A$ an
[abelian variety](../../../not-yet-classified/abelian-schemes/abelian-scheme.md) over $K$, $A^\vee$
its [dual abelian variety](../../dual-abelian-variety.md), and $\mathcal{A}$, $\mathcal{A}'$ the
[Néron models](../../neron-model.md) of $A$ and $A^\vee$ over $\mathcal{O}$. Then the Arakelov
invertible sheaves $\omega_{\mathcal{A}}^{\otimes 2}$ and $\omega_{\mathcal{A}'}^{\otimes 2}$, with
the metrics of the [degree formula](degree-formula-for-an-isogeny.md), are isomorphic; in particular

$$\deg(\omega_{\mathcal{A}}) = \deg(\omega_{\mathcal{A}'}) .$$

Choose an ample invertible sheaf $L$ on $A$; its [polarization](../../polarization.md) $u_K =
\varphi_L \colon A \to A^\vee$ is an isogeny equal to its own dual, up to the biduality
isomorphism. Let $u \colon \mathcal{A} \to \mathcal{A}'$ be its extension and $d$ its degree. The
[product of the differents](different-times-dual-different.md) gives $\mathcal{D}_u^2 = (d)$, so
$1/d$ trivializes $\mathcal{D}_u^{-2}$, and with the metrics at infinity of the [archimedean
factor](archimedean-factor-of-the-different.md), where $\|1/d\|_\sigma = 1$, it is a trivialization of
Arakelov sheaves. Since $\omega_{\mathcal{A}} = \omega_{\mathcal{A}'} \otimes \mathcal{D}_u^{-1}$ as
Arakelov sheaves, $\omega_{\mathcal{A}}^{\otimes 2} \cong \omega_{\mathcal{A}'}^{\otimes 2}$. For the
degrees alone: by the degree formula, $\deg(\omega_{\mathcal{A}}) - \deg(\omega_{\mathcal{A}'}) =
-\frac{[K:\mathbb{Q}]}{2} \log d + \log \# (\mathcal{O} / \mathcal{D}_u)$, and $\# (\mathcal{O} /
\mathcal{D}_u)^2 = \# (\mathcal{O} / d \mathcal{O}) = d^{[K : \mathbb{Q}]}$.

## Depends on

- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), for $\deg(\omega_{\mathcal{A}})$
  and its metrics
- [Dual abelian variety](../../dual-abelian-variety.md)
- [Néron model of an abelian variety](../../neron-model.md)

## Proof depends on

- [Different of an isogeny and of its dual](different-times-dual-different.md), for $\mathcal{D}_u^2 =
  (d)$
- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), item 1
- [Archimedean factor of the different of an isogeny](archimedean-factor-of-the-different.md), for
  the metrics of $\mathcal{D}_u^{-1}$
- [Polarization](../../polarization.md), for the isogeny $\varphi_L$ and its symmetry $\varphi_L =
  \varphi_L^\vee \circ \kappa_A$
- [Abelian varieties are projective](../../abelian-varieties-are-projective.md), for an ample $L$

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: Introduction, p. 199 ($\deg(\omega_A) =
  \deg(\omega_{A'})$, with a local proof, for any Néron model); Corollaire 2.1.3 and its proof, p. 207.
