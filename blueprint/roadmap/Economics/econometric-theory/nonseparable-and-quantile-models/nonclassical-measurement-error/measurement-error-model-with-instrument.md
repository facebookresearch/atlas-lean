# Nonclassical measurement error model with an instrument

Let $y$ be a dependent variable, $x^*$ an unobserved true regressor, $x$ its observed error-contaminated measurement and $z$ an instrument (or a repeated measurement), with supports $\mathcal{Y}, \mathcal{X}, \mathcal{X}^*, \mathcal{Z}$, where $\mathcal{X}, \mathcal{X}^* \subseteq \mathbb{R}^{n_x}$ and $\mathcal{Z} \subseteq \mathbb{R}^{n_z}$; $x, x^*, z$ are jointly continuously distributed and $y$ may be continuous or discrete. Write $f_{a \mid b}$ for the density of $a$ given $b$.

- **Integral operators.** For random variables $a, b$ with supports $A, B$ and a space $G(A)$ of functions on $A$, the operator $L_{b \mid a}$ maps $g \in G(A)$ to the function $[L_{b \mid a} g](b) = \int_A f_{b \mid a}(b \mid a)\, g(a)\, da$ on $B$. It is *injective* if its inverse is defined on its range, that is, if $L_{b \mid a} g = 0$ implies $g = 0$. The function spaces used are $L^1(A)$ and its subspace $L^1_{\mathrm{bnd}}(A)$ of bounded integrable functions.
- **Outcome operators.** For each $y \in \mathcal{Y}$, $L_{y; x \mid z}$ maps $g$ on $\mathcal{Z}$ to

    $$
    [L_{y; x \mid z} g](x) = \int_{\mathcal{Z}} f_{yx \mid z}(y, x \mid z)\, g(z)\, dz,
    $$

    and the *diagonal operator* $\Delta_{y; x^*}$ maps $g$ on $\mathcal{X}^*$ to $[\Delta_{y; x^*} g](x^*) = f_{y \mid x^*}(y \mid x^*)\, g(x^*)$.

The model assumes:

1. The joint distribution of $(y, x, x^*, z)$ has a bounded density with respect to the product of a dominating measure $\mu$ on $\mathcal{Y}$ and Lebesgue measure on $\mathcal{X} \times \mathcal{X}^* \times \mathcal{Z}$, and all its marginal and conditional densities are bounded.
2. (Exclusion) $f_{y \mid x x^* z}(y \mid x, x^*, z) = f_{y \mid x^*}(y \mid x^*)$ and $f_{x \mid x^* z}(x \mid x^*, z) = f_{x \mid x^*}(x \mid x^*)$ for all values in the supports.
3. (Injectivity) The operators $L_{x \mid x^*}$ and $L_{z \mid x}$ are injective, for $G = L^1$ or for $G = L^1_{\mathrm{bnd}}$, with the same choice of $G$ for both and throughout.
4. (Distinct outcome distributions) For all $x_1^* \ne x_2^*$ in $\mathcal{X}^*$, the set $\{y : f_{y \mid x^*}(y \mid x_1^*) \ne f_{y \mid x^*}(y \mid x_2^*)\}$ has positive probability under the marginal distribution of $y$.
5. (Location normalization) There is a known functional $M$, mapping densities on $\mathcal{X}$ to $\mathbb{R}^{n_x}$, with $M[f_{x \mid x^*}(\cdot \mid x^*)] = x^*$ for all $x^* \in \mathcal{X}^*$. Examples are the mean $M[f] = \int x f(x)\, dx$ (which covers classical error, $x = x^* + \varepsilon$ with $E[\varepsilon \mid x^*] = 0$), the mode $M[f] = \arg\max_x f(x)$, and, for scalar $x$, the $\tau$-quantile $M[f] = \inf\{t : \int \mathbf{1}(x \le t) f(x)\, dx \ge \tau\}$.

The measurement error $x - x^*$ may depend on $x^*$.

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and functional-analysis notation (joint and conditional densities, $L^1$ spaces, integral operators).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- Y. Hu and S. M. Schennach, "Instrumental variable treatment of nonclassical measurement error models", *Econometrica* 76(1):195–216, 2008, <https://doi.org/10.1111/j.0012-9682.2008.00823.x>: Section 2, Assumptions 1–5, Definition 1, equations (2)–(4); Appendix, the definitions of $L_{y; x \mid z}$ and $\Delta_{y; x^*}$.
