# Faltings's arithmetic Riemann–Roch theorem for surfaces

For any admissible Hermitian line bundle $\overline{\mathcal{L}}$ on a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$ of genus $g \ge 1$, Faltings's arithmetic Riemann–Roch theorem expresses $\chi_{\mathrm{Falt}}(\overline{\mathcal{L}})$ via $(\overline{\mathcal{L}} \cdot \overline{\mathcal{L}} \otimes \overline{\omega}^{-1})_{\mathrm{Ar}}$.

**Theorem (Faltings, 1984, Theorems 1 and 3 — Arithmetic Riemann–Roch for surfaces).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface of generic genus $g \ge 1$, and let $\overline{\mathcal{L}}$ be an Arakelov admissible Hermitian line bundle on $\mathcal{X}$. Endow the determinant of cohomology $\lambda(\mathcal{L}) = \det R\pi_* \mathcal{L}$ on $\operatorname{Spec}\mathcal{O}_K$ with Faltings's canonical metric (characterized uniquely up to a universal constant by compatibility with tensoring by sections via the residue map and agreement with the $L^2$ Hodge metric on $\lambda(\omega_{\mathcal{X}/\mathcal{O}_K}) = \det \pi_* \omega_{\mathcal{X}/\mathcal{O}_K}$), and define the Faltings arithmetic Euler characteristic

$$
\chi_{\mathrm{Falt}}(\overline{\mathcal{L}}) := \widehat{\deg}\bigl(\lambda(\mathcal{L}),\, \|\cdot\|_{\mathrm{Falt}}\bigr) \in \mathbb{R}.
$$

Then:

$$
\chi_{\mathrm{Falt}}(\overline{\mathcal{L}}) = \frac{1}{2}\bigl(\overline{\mathcal{L}} \cdot \overline{\mathcal{L}} \otimes \overline{\omega}_{\mathcal{X}/\mathcal{O}_K}^{-1}\bigr)_{\mathrm{Ar}} + \chi_{\mathrm{Falt}}(\overline{\mathcal{O}}_{\mathcal{X}}).
$$

Furthermore, $\chi_{\mathrm{Falt}}(\overline{\mathcal{O}}_{\mathcal{X}}) = \widehat{\deg}(\det \pi_* \overline{\omega}_{\mathcal{X}/\mathcal{O}_K})$ satisfies the arithmetic Noether formula on semistable models (linked below).

## Expansion

This is an umbrella theorem linking Faltings's surface calculus to the higher-dimensional Gillet–Soulé arithmetic Riemann–Roch theorem. Required sub-nodes include:

- existence and uniqueness of the Faltings metric on $\lambda(\mathcal{L})$ for line bundles on a compact Riemann surface of genus $g \ge 1$ (Faltings 1984, Theorem 1);
- comparison between Faltings's metric and the Quillen metric via Ray–Singer analytic torsion and Faltings's $\delta$-invariant (Deligne 1987);
- induction on divisors via short exact sequences $0 \to \mathcal{L} \to \mathcal{L}(E) \to \mathcal{L}(E)|_E \to 0$ and the arithmetic adjunction formula.

## Depends on

- [Arakelov–Faltings arithmetic adjunction formula](faltings-adjunction-formula.md)
- [Arithmetic Riemann–Roch theorem](../../../arakelov-geometry/characteristic-classes-and-riemann-roch/arithmetic-riemann-roch-theorem.md)
- [Noether's formula for curves over $\overline{\mathbb{Q}}$](../../../algebraic-curves/arakelov-invariants-of-curves/noether-formula.md)

## Proof depends on

- [Arakelov–Faltings arithmetic adjunction formula](faltings-adjunction-formula.md)
- [Analytic torsion and Quillen metrics](../../../arakelov-geometry/characteristic-classes-and-riemann-roch/analytic-torsion-and-quillen-metrics.md)
- [Noether's formula for curves over $\overline{\mathbb{Q}}$](../../../algebraic-curves/arakelov-invariants-of-curves/noether-formula.md)

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2, 387–424, Theorems 1 and 3, <https://doi.org/10.2307/2007043>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter V, §2, Theorem 2.1, <https://doi.org/10.1007/978-1-4612-1031-3>.
- Pierre Deligne, *Le déterminant de la cohomologie*, in *Current Trends in Arithmetical Algebraic Geometry*, Contemporary Mathematics 67, American Mathematical Society, 1987, 93–177, <https://doi.org/10.1090/conm/067/902592>.
