# Benoit–Doty radius of gyration of the worm-like chain

For a Kratky–Porod worm-like chain of contour length $L_c > 0$ and persistence length $L_p > 0$, the exact Benoit–Doty formula expresses the mean-square radius of gyration $\mathbb{E}[R_g^2]$ in closed form, interpolating smoothly between $L_c^2/12$ for rigid rods and $L_p L_c/3$ for flexible coils.

**Setting.** Let $\mathbf{r}(s)$ ($0 \le s \le L_c$) be a worm-like chain with jointly measurable unit tangent field $\mathbf{u}(s) = \mathbf{r}'(s)$ and exponential tangent correlation $\mathbb{E}[\mathbf{u}(s)\cdot\mathbf{u}(s')] = e^{-|s-s'|/L_p}$ for $L_c > 0$ and $L_p > 0$. Define the squared radius of gyration by the continuum double-average identity

$$R_g^2 = \frac{1}{2 L_c^2} \int_0^{L_c} \int_0^{L_c} |\mathbf{r}(s) - \mathbf{r}(s')|^2\, ds\, ds'.$$

**Theorem (Benoit–Doty).** For every $L_c > 0$ and $L_p > 0$, the mean-square radius of gyration is

$$\mathbb{E}[R_g^2] = \frac{1}{3} L_p L_c - L_p^2 + \frac{2 L_p^3}{L_c} - \frac{2 L_p^4}{L_c^2}\bigl(1 - e^{-L_c/L_p}\bigr).$$

Moreover, writing $x = L_c / L_p > 0$,

1. **Rigid-rod limit ($x \to 0^+$):** $\mathbb{E}[R_g^2] / L_c^2 \to 1/12$.
2. **Gaussian-coil limit ($x \to \infty$):** $\mathbb{E}[R_g^2] / (L_p L_c) \to 1/3$, matching the Debye ideal-chain ratio $\mathbb{E}[R_g^2] / \mathbb{E}[R^2] \to 1/6$.

## Depends on

- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)
- [Kuhn length and ideal Gaussian chain](kuhn-length-and-ideal-gaussian-chain.md)

## Proof depends on

- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- H. Benoit and P. Doty, "Light Scattering from Non-Gaussian Chains", *The Journal of Physical Chemistry* 57(9) (1953), 958–963, Sec. II, Eq. (11). <https://doi.org/10.1021/j150510a025>
- M. Rubinstein and R. H. Colby, *Polymer Physics*, Oxford University Press (2003), Ch. 2 (radius of gyration of ideal and worm-like chains). <https://doi.org/10.1093/oso/9780198520597.001.0001>
