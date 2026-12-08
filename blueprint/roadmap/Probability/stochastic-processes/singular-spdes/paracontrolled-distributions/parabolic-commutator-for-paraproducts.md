# Parabolic commutator estimate for the Duhamel integral and paraproducts

Commuting the Duhamel heat operator $\mathcal{I}$ past a paraproduct $f \prec g$ gains $2 + \alpha$ derivatives in space, showing that solutions of $(\partial_t - \Delta) u = f \prec g$ are automatically paracontrolled by $\mathcal{I}(g)$ with derivative $f$.

Let $T > 0$, let $\alpha \in (0, 1)$ and $\beta \in \mathbb{R}$, and let $\mathcal{I}(h)(t) := \int_0^t P_{t - s} h(s)\,ds$ be the Duhamel solution operator of the heat equation $\mathcal{L} = \partial_t - \Delta$ on $\mathbb{T}^d$ with zero initial data. Denote by $\mathcal{L}_T^\alpha := C_T \mathcal{C}^\alpha \cap C_T^{\alpha/2} L^\infty$ the parabolic Hölder space with norm $\|f\|_{\mathcal{L}_T^\alpha} := \|f\|_{C_T \mathcal{C}^\alpha} + \|f\|_{C_T^{\alpha/2} L^\infty}$.

**Lemma (Parabolic Schauder commutator).** For every $f \in \mathcal{L}_T^\alpha$ and $g \in C_T \mathcal{C}^\beta$, the modified space-time paraproduct $f \prec\!\!\!\prec g$, which smooths $f$ in time at each dyadic scale $2^{-2j}$, satisfies

$$
\bigl\|\mathcal{L}(f \prec\!\!\!\prec g) - f \prec\!\!\!\prec (\mathcal{L} g)\bigr\|_{C_T \mathcal{C}^{\alpha + \beta - 2}} \lesssim \|f\|_{\mathcal{L}_T^\alpha}\, \|g\|_{C_T \mathcal{C}^\beta}
$$

and

$$
\bigl\|f \prec g - f \prec\!\!\!\prec g\bigr\|_{C_T \mathcal{C}^{\alpha + \beta}} \lesssim \|f\|_{C_T^{\alpha/2} L^\infty}\, \|g\|_{C_T \mathcal{C}^\beta}.
$$

These are GIP, Section 5, Lemma 5.1, (37)–(38).

## Depends on

- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Proof depends on

- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Sources

- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Section 5, Lemma 5.1, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
- M. Gubinelli and N. Perkowski, *KPZ Reloaded*, Comm. Math. Phys. 349 (2017), 165–269, Section 2, Lemma 2.8, [Springer](https://doi.org/10.1007/s00220-016-2788-3). Locators are those of the author's copy at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
