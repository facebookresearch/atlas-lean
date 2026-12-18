# Faltings height of a product of abelian varieties

Let $K$ be a number field and $A_1$, $A_2$
[abelian varieties](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $K$ of
dimensions $g_1$ and $g_2$.

1. $h_F(A_1 \times A_2) = h_F(A_1) + h_F(A_2)$, for the [stable Faltings height](../faltings-height.md)
   $h_F$.
2. With the Néron models $\mathcal{A}_1$, $\mathcal{A}_2$ of $A_1$, $A_2$ and the degrees of the
   [degree formula](degree-formula-for-an-isogeny.md), the Néron model of $A_1 \times A_2$ is
   $\mathcal{A}_1 \times_{\mathcal{O}_K} \mathcal{A}_2$ and $\deg(\omega_{\mathcal{A}_1 \times
   \mathcal{A}_2}) = \deg(\omega_{\mathcal{A}_1}) + \deg(\omega_{\mathcal{A}_2})$.

Let $L/K$ be a finite extension over which $A_1$ and $A_2$ have semi-abelian models $\mathcal{A}_1$
and $\mathcal{A}_2$ over $\mathcal{O}_L$ (take one extension for each and their compositum: the base
change of a semi-abelian model is one). Then $\mathcal{A}_1 \times_{\mathcal{O}_L} \mathcal{A}_2$ is
a semi-abelian model of $(A_1 \times A_2)_L$, its Lie algebra along the unit section is
$\operatorname{Lie} \mathcal{A}_1 \oplus \operatorname{Lie} \mathcal{A}_2$, and so $\omega =
\omega_1 \otimes \omega_2$, with $s_1 \otimes s_2 \mapsto \mathrm{pr}_1^* s_1 \wedge \mathrm{pr}_2^*
s_2$. For each embedding $\sigma \colon L \to \mathbb{C}$, Fubini's theorem gives

$$\frac{1}{2^{g_1 + g_2}} \int_{(A_1 \times A_2)_\sigma(\mathbb{C})} \lvert s \wedge \bar s \rvert =
\frac{1}{2^{g_1}} \int_{A_{1,\sigma}(\mathbb{C})} \lvert s_1 \wedge \bar s_1 \rvert \cdot
\frac{1}{2^{g_2}} \int_{A_{2,\sigma}(\mathbb{C})} \lvert s_2 \wedge \bar s_2 \rvert$$

for $s = \mathrm{pr}_1^* s_1 \wedge \mathrm{pr}_2^* s_2$, where $i^{(g_1 + g_2)^2} = i^{g_1^2}\,
i^{g_2^2} (-1)^{g_1 g_2}$ matches the sign of moving $\bar s_1$ past $s_2$. So $\|s\|_\sigma =
\|s_1\|_\sigma \|s_2\|_\sigma$, while $\# (\omega / s \mathcal{O}_L) = \# (\omega_1 / s_1
\mathcal{O}_L) \cdot \# (\omega_2 / s_2 \mathcal{O}_L)$: this index is the norm of the ideal $s
\omega^{-1} = (s_1 \omega_1^{-1}) (s_2 \omega_2^{-1})$, and the norm is multiplicative. The Arakelov degrees
therefore add, and dividing by $[L : \mathbb{Q}]$ gives 1. The same computation over $K$, with the
[Néron model of a product](../../../../arithmetic-geometry/neron-models/prod.md), gives 2.

## Depends on

- [Stable Faltings height](../faltings-height.md)
- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), for $\deg(\omega_{\mathcal{A}})$
  in item 2
- [Abelian scheme](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties

## Proof depends on

- [Néron model of a product](../../../../arithmetic-geometry/neron-models/prod.md), for item 2

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: §1.3, p. 202 ($\omega_{\mathcal{A}} =
  \det(\operatorname{Lie} \mathcal{A})^\vee$) and §1.4, p. 205 (the metrics at infinity), which the
  computation above uses.
