# Zhang's admissible pairing and positivity of the dualizing sheaf

Zhang's admissible pairing refines Arakelov's pairing on curves over number fields using metrized reduction graphs at bad places; the strict positivity $\omega_a^2 > 0$ of the admissible self-intersection of the dualizing sheaf is equivalent to the Bogomolov conjecture for curves of genus $g \ge 2$.

**Theorem (Zhang, 1993, Theorems 5.5 and 5.6 and Corollary 5.7; Ullmo, 1998, Théorème 1.2).** Let $C$ be a smooth projective geometrically connected curve of genus $g \ge 2$ over a number field $K$ with minimal regular semistable model $\mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$. Equipping the dualizing sheaf $\omega_C$ with Zhang's canonical admissible adelic metric at every place $v$ of $K$ (the Arakelov metric at archimedean places and the equilibrium measure metric on the polarized reduction graph $\Gamma_v$ at non-archimedean places) defines the **admissible self-intersection** $\omega_a^2 \in \mathbb{R}$, satisfying:

1. (**Comparison with Arakelov self-intersection**, Zhang 1993, Theorem 5.5) $\omega_a^2 = (\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot \overline{\omega}_{\mathcal{X}/\mathcal{O}_K})_{\mathrm{Ar}} - \sum_v \epsilon_v(C) \log N(v)$, where $\epsilon_v(C) \ge 0$ is Zhang's local graph invariant at bad places $v$;
2. (**Equivalence with the Bogomolov conjecture**, Zhang 1993, Theorem 5.6 and Corollary 5.7 (1)) For the canonical Abel–Jacobi embedding of $C$ into $J_C$ centered at a divisor class $D_0$ of degree $1$ with $(2g-2)D_0 = K_C$, letting $\hat{h}_{\mathrm{NT}}(x) = \langle x, x \rangle_{\mathrm{NT}} = 2\,\hat{h}_\Theta(x)$ be the canonical Néron–Tate height normalized as in the Faltings–Hriljac theorem and $\hat{h}_K(x) = [K : \mathbb{Q}]\,\hat{h}_{\mathrm{NT}}(x)$ its normalization over $K$ (as in Zhang 1993, §5),

$$
\mu^{\mathrm{ess}}_{\hat{h}_K}(C) \;\ge\; \frac{\omega_a^2}{4(g - 1)} \qquad \text{and} \qquad \omega_a^2 > 0 \iff \mu^{\mathrm{ess}}_{\hat{h}_K}(C) > 0;
$$

3. (**Strict positivity**, Ullmo 1998, Théorème 1.2) For the minimal regular semistable model $\mathcal{X}/\mathcal{O}_K$ of a smooth projective curve $C$ of genus $g \ge 2$ over a number field $K$, $\omega_a^2 > 0$ and $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot \overline{\omega}_{\mathcal{X}/\mathcal{O}_K})_{\mathrm{Ar}} > 0$.

## Expansion


A formalizable breakdown requires:

- Chinburg–Rumely capacity theory and Zhang's harmonic analysis / admissible Green functions on metrized dual graphs $\Gamma_v$ of semistable models;
- Zhang's local invariant $\epsilon_v(C) \ge 0$ and the comparison formula between $\omega_a^2$ and $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K}^2)_{\mathrm{Ar}}$ (Zhang 1993, Theorem 5.5);
- Zhang's Gross–Schoen cycle formula relating $\omega_a^2$ to the canonical height of the modified diagonal cycle on $C^3$ (Zhang 2010).

Ullmo's §2.1, Lemmas 2.1 and 2.2, supplies two height inputs to the positivity argument: uniform approximation by Arakelov model heights and the Abel–Jacobi height identity when the admissible self-intersection is zero.

## Depends on

- [Ullmo's theorem: the Bogomolov conjecture for curves](ullmo-bogomolov-conjecture-for-curves.md)
- [Faltings–Hriljac theorem](../neron-tate-heights-and-faltings-theory/faltings-hriljac-theorem.md)
- [Faltings' bounds for the self-intersection of the dualizing sheaf](../../../algebraic-curves/arakelov-invariants-of-curves/faltings-self-intersection-bounds.md)
- [Uniform model approximation of the admissible dualizing height](uniform-model-approximation-of-admissible-dualizing-height.md)
- [Abel–Jacobi height identity at zero admissible self-intersection](abel-jacobi-height-identity-at-zero-admissible-self-intersection.md)

## Proof depends on

- [Ullmo's theorem: the Bogomolov conjecture for curves](ullmo-bogomolov-conjecture-for-curves.md)
- [Faltings' bounds for the self-intersection of the dualizing sheaf](../../../algebraic-curves/arakelov-invariants-of-curves/faltings-self-intersection-bounds.md)
- [Uniform model approximation of the admissible dualizing height](uniform-model-approximation-of-admissible-dualizing-height.md)
- [Abel–Jacobi height identity at zero admissible self-intersection](abel-jacobi-height-identity-at-zero-admissible-self-intersection.md)

## Sources

- Shou-Wu Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), no. 1, 171–193, Theorems 5.5 and 5.6 and Corollary 5.7, <https://doi.org/10.1007/BF01232429>.
- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, Théorème 1.2, <https://doi.org/10.2307/120987>.
- Shou-Wu Zhang, *Gross–Schoen cycles and dualising sheaves*, Inventiones Mathematicae 179 (2010), no. 1, 1–73, <https://doi.org/10.1007/s00222-009-0209-3>.
