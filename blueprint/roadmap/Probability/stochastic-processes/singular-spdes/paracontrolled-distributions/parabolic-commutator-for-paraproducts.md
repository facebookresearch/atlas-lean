# Parabolic commutator estimate for the Duhamel integral and paraproducts

Commuting the Duhamel heat operator $\mathcal{I}$ past a paraproduct $f \prec g$ gains $2 + \alpha$ derivatives in space, showing that solutions of $(\partial_t - \Delta) u = f \prec g$ are automatically paracontrolled by $\mathcal{I}(g)$ with derivative $f$.

Let $T > 0$, let $\alpha \in (0, 1)$ and $\beta \in \mathbb{R}$, and let $\mathcal{I}(h)(t) := \int_0^t P_{t - s} h(s)\,ds$ be the Duhamel solution operator of the heat equation $\mathcal{L} = \partial_t - \Delta$ on $\mathbb{T}^d$ with zero initial data. Denote by $\mathcal{L}_T^\alpha := C_T \mathcal{C}^\alpha \cap C_T^{\alpha/2} L^\infty$ the parabolic Hölder space with norm $\|f\|_{\mathcal{L}_T^\alpha} := \|f\|_{C_T \mathcal{C}^\alpha} + \|f\|_{C_T^{\alpha/2} L^\infty}$.

**Lemma (Parabolic Schauder commutator).** For every $f \in \mathcal{L}_T^\alpha$ and $g \in C_T \mathcal{C}^\beta$, the parabolic commutator $\mathcal{I}(f \prec g) - f \prec \mathcal{I}(g)$ enjoys an extra $\alpha$ derivatives of spatial regularity beyond $\beta + 2$:

$$
\bigl\|\mathcal{I}(f \prec g) - f \prec \mathcal{I}(g)\bigr\|_{C_T \mathcal{C}^{\alpha + \beta + 2}} \lesssim \|f\|_{\mathcal{L}_T^\alpha}\, \|g\|_{C_T \mathcal{C}^\beta}.
$$

Analogously, using the modified space-time paraproduct $f \prec\!\!\!\prec g$ that smooths $f$ in time at each dyadic scale $2^{-2j}$, one obtains $\|\mathcal{I}(f \prec\!\!\!\prec g) - f \prec\!\!\!\prec \mathcal{I}(g)\|_{C_T \mathcal{C}^{\alpha + \beta + 2}} \lesssim \|f\|_{\mathcal{L}_T^\alpha} \|g\|_{C_T \mathcal{C}^\beta}$ while preserving $\mathcal{L}(f \prec\!\!\!\prec g) - f \prec\!\!\!\prec \mathcal{L} g$ as a lower-order remainder.

## Depends on

- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Proof depends on

- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Sources

- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Section 5.1, Lemma 5.3, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
- M. Gubinelli and N. Perkowski, *KPZ Reloaded*, Comm. Math. Phys. 349 (2017), 165–269, Section 2, Lemma 2.5, [Springer](https://doi.org/10.1007/s00220-016-2788-3).
