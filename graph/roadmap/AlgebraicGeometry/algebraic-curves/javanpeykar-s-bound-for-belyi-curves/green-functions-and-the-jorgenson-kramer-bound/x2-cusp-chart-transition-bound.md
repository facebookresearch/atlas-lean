# Transition derivative bound for cusp charts of $X(2)$

**Lemma (Javanpeykar, Lemma 3.4.1).** Let $(B_\kappa,z_\kappa)$ and $(B_{\kappa'},z_{\kappa'})$ be the standard unit-disc charts at two cusps of the compact modular curve $X(2)$. On their overlap,

$$\left|\frac{dz_\kappa}{dz_{\kappa'}}\right|\le 4\exp(3\pi/2).$$

For distinct cusps, work in the upper-half-plane coordinates used in the proof of Lemma 3.4.1. Write $\tau$ for a lift in the coordinate at the denominator cusp, and $\gamma\tau$ for the corresponding lift in the coordinate at the numerator cusp, with $\gamma=\begin{pmatrix}a&b\\c&d_0\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$ and $c\ne 0$. The absolute value of the transition derivative is

$$\frac{\exp\bigl(\pi(\operatorname{Im}\tau-\operatorname{Im}(\gamma\tau))\bigr)}{|c\tau+d_0|^2}.$$

On the overlap both imaginary parts exceed $1/2$. Since $|c\tau+d_0|\ge\operatorname{Im}\tau$, the identity $\operatorname{Im}(\gamma\tau)=\operatorname{Im}\tau/|c\tau+d_0|^2$ bounds $\operatorname{Im}(\gamma\tau)$ by $2$. Interchanging the two coordinates bounds $\operatorname{Im}\tau$ by $2$ as well. The exponential is therefore bounded by $\exp(3\pi/2)$ and the reciprocal squared denominator by $4$. For the same chart the transition derivative is $1$.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Lemma 3.4.1 and its proof, p. 108.
