# Norm bound for the eight product periods in the Zarhin product

Let $A$ and $B$ be abelian varieties over a number field $k$ of dimensions $g$ and $b$ with $g \le
b$. Let $Z = Z(A) \times Z(B)^{128b}$ with the product principal
[polarization](../polarization.md), where $Z(C) = (C \times \widehat C)^4$ carries a principal
polarization over $k$ by [Zarhin's trick](../zarhin-trick.md). Let $\sigma_0 \colon k
\hookrightarrow \mathbb{C}$ minimize $g^2/\lambda(\Omega_{Z(A)_{\sigma_0}})^2 +
16b^3/\lambda(\Omega_{Z(B)_{\sigma_0}})^2$. With the [eight short periods determining the Zarhin
product](eight-short-periods-determine-zarhin-product.md) $\omega_1, \dots, \omega_8$ of
$Z(A)_{\sigma_0}$ and a free family $\chi_1, \dots, \chi_{16b}$ of $\Omega_{Z(B)_{\sigma_0}}$, form
the eight product periods $\varpi_i = (\omega_i, \mathbf{0}, \dots, \mathbf{0}, \chi_1, \dots,
\chi_{16b}, \mathbf{0}, \dots, \mathbf{0}) \in \Omega_{Z_{\sigma_0}}$ for $1 \le i \le 8$. Then every
$i \in \lbrace 1, \dots, 8\rbrace $ satisfies

$$\Vert \varpi_i\Vert _{\sigma_0}^2 \le e^{12.5} b^4 \max(1, h_F(A), h_F(B)),$$

where $h_F$ is the [stable Faltings height](../stable-faltings-height/faltings-height.md).

## Expansion

- The numerical bound $\frac{6 \times 16^2}{(7/8)\pi}(136 + 68\log(16\pi^2)) \le e^{12.5}$ for
  $\varepsilon = 1/8$.

## Depends on

- [Stable Faltings height](../stable-faltings-height/faltings-height.md), for $h_F(A)$ and $h_F(B)$
- [Zarhin's trick](../zarhin-trick.md), for the principal polarizations of $Z(A)$ and $Z(B)$
- [Polarization](../polarization.md), for the product principal polarization of $Z$
- [Eight short periods determine the Zarhin product of a simple abelian variety](eight-short-periods-determine-zarhin-product.md), for $\omega_1, \dots, \omega_8$

## Proof depends on

- [Transference bound for the period lattice of a polarized abelian variety](period-lattice-transference-bound.md), for
  $\Lambda(\Omega)^2 \le (16g)^2/\lambda(\Omega)^2$ with $h^0 = 1$
- [Autissier's matrix lemma](autissier-matrix-lemma-proof/matrix-lemma.md), with $\varepsilon = 1/8$, for the average
  over $\sigma \colon k \hookrightarrow \mathbb{C}$
- [Raynaud's estimate for the Faltings height under
  isogeny](../stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md), for the heights $8 h_F(A)$
  and $8 h_F(B)$ of $Z(A)$ and $Z(B)$

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: Lemme 8.4, p. 2094.
