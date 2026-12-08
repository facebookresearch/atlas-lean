# Zhang's admissible pairing and positivity of the dualizing sheaf

Zhang's admissible pairing refines Arakelov's pairing on curves over number fields using metrized reduction graphs at bad places; the strict positivity $\omega_a^2 > 0$ of the admissible self-intersection of the dualizing sheaf is equivalent to the Bogomolov conjecture for curves of genus $g \ge 2$.

**Theorem (Zhang, 1993 — Admissible pairing and equivalence with Bogomolov).** Let $C$ be a smooth projective geometrically connected curve of genus $g \ge 2$ over a number field $K$. Equipping the dualizing sheaf $\omega_C$ with Zhang's canonical admissible adelic metric at every place $v$ of $K$ (the Arakelov metric at archimedean places and the equilibrium measure metric on the polarized reduction graph $\Gamma_v$ at non-archimedean places) defines the **admissible self-intersection** $\omega_a^2 \in \mathbb{R}$, satisfying:

1. (**Comparison with Arakelov self-intersection**) $\omega_a^2 = (\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot \overline{\omega}_{\mathcal{X}/\mathcal{O}_K})_{\mathrm{Ar}} - \sum_v \epsilon_v(C) \log N(v)$ (over a semistable model $\mathcal{X}$), where $\epsilon_v(C) \ge 0$ is Zhang's local graph invariant at bad places $v$;
2. (**Relation to the essential minimum**) For any canonical Abel–Jacobi embedding of $C$ into $J_C$ (centered at a divisor class $D_0$ of degree $1$ with $(2g-2)D_0 = K_C$), letting $\hat{h}_{\mathrm{NT}}(x) = \langle x, x \rangle_{\mathrm{NT}} = 2\,\hat{h}_\Theta(x)$ be the canonical Néron–Tate height on $J_C$ normalized as in the Faltings–Hriljac theorem,

$$
\frac{\omega_a^2}{4(g - 1)} \;\le\; \mu^{\mathrm{ess}}_{\hat{h}_{\mathrm{NT}}}(C) \;\le\; \frac{\omega_a^2}{2(g - 1)}, \qquad \text{so } \omega_a^2 > 0 \iff \mu^{\mathrm{ess}}_{\hat{h}_{\mathrm{NT}}}(C) > 0;
$$

3. (**Strict positivity**) By Ullmo's theorem, $\omega_a^2 > 0$ (and hence $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot \overline{\omega}_{\mathcal{X}/\mathcal{O}_K})_{\mathrm{Ar}} > 0$) for every smooth projective curve of genus $g \ge 2$ over a number field.

## Expansion

A formalizable breakdown requires:

- Chinburg–Rumely capacity theory and Zhang's harmonic analysis / admissible Green functions on metrized dual graphs $\Gamma_v$ of semistable models;
- Zhang's local invariant $\epsilon_v(C) \ge 0$ and the comparison formula between $\omega_a^2$ and $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K}^2)_{\mathrm{Ar}}$ (Zhang 1993, Theorem 5.5);
- Zhang's Gross–Schoen cycle formula relating $\omega_a^2$ to the canonical height of the modified diagonal cycle on $C^3$ (Zhang 2010).

## Depends on

- [Ullmo's theorem: the Bogomolov conjecture for curves](ullmo-bogomolov-conjecture-for-curves.md)
- [Faltings–Hriljac theorem](../neron-tate-heights-and-faltings-theory/faltings-hriljac-theorem.md)
- [Faltings' bounds for the self-intersection of the dualizing sheaf](../../../algebraic-curves/arakelov-invariants-of-curves/faltings-self-intersection-bounds.md)
- [Dominated model approximations make the completed point height admissible](../../../arakelov-geometry/adelic-metrics-and-heights/admissible.md)

## Proof depends on

- [Ullmo's theorem: the Bogomolov conjecture for curves](ullmo-bogomolov-conjecture-for-curves.md)
- [Faltings' bounds for the self-intersection of the dualizing sheaf](../../../algebraic-curves/arakelov-invariants-of-curves/faltings-self-intersection-bounds.md)

## Sources

- Shou-Wu Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), no. 1, 171–193, Theorems 5.5 and 5.6, <https://doi.org/10.1007/BF01232429>.
- Shou-Wu Zhang, *Gross–Schoen cycles and dualising sheaves*, Inventiones Mathematicae 179 (2010), no. 1, 1–73, <https://doi.org/10.1007/s00222-009-0209-3>.
