# Ventilation–perfusion inequality widens the alveolar–arterial gradient

Because the oxygen–hemoglobin dissociation curve is strictly concave over the upper physiological tension range, mixing blood from parallel lung units with unequal ventilation–perfusion ratios strictly lowers mixed-arterial oxygen tension below both the perfusion-weighted and ventilation-weighted mean alveolar tensions.

**Theorem.** Consider $m \ge 2$ parallel gas-exchanging lung units sharing common inspired oxygen tension $P_{I\mathrm{O}_2} > 0$ and mixed-venous oxygen content $C_{\bar{v}\mathrm{O}_2} \ge 0$, with positive perfusions $\dot{Q}_i > 0$, perfusion weights $w_i = \dot{Q}_i / \sum_{j=1}^m \dot{Q}_j > 0$, ventilation–perfusion ratios $r_i = \dot{V}_{A,i} / \dot{Q}_i > 0$, ventilation weights $v_i = w_i r_i / \sum_{j=1}^m w_j r_j$, and alveolar oxygen tensions $P_{A,i} \in I$ satisfying the [ventilation–perfusion mass-balance equation](ventilation-perfusion-ratio-mass-balance.md) on an open interval $I \subset (0, P_{I\mathrm{O}_2})$ where the [blood oxygen content](../oxygen-content-of-blood.md) $C : I \to (C_{\bar{v}\mathrm{O}_2}, \infty)$ (incorporating the [oxygen–hemoglobin dissociation curve](../oxygen-hemoglobin-dissociation-curve.md)) is continuous, strictly increasing, and strictly concave. Assume end-capillary equilibration $C_{c',i} = C(P_{A,i})$, and define the perfusion-weighted mean $\bar{P}_A = \sum_{i=1}^m w_i P_{A,i}$, the ventilation-weighted mean $\bar{P}_A^{(V)} = \sum_{i=1}^m v_i P_{A,i}$, the mixed-arterial content $C_a = \sum_{i=1}^m w_i C(P_{A,i})$, and mixed-arterial tension $P_a = C^{-1}(C_a) \in I$.

**1. (Content depression.)** $C_a \le C(\bar{P}_A)$, with strict inequality $C_a < C(\bar{P}_A)$ whenever the tensions $(P_{A,i})$ are not all equal.

**2. (Positive alveolar-to-arterial tension difference.)** Whenever $(P_{A,i})$ are not all equal, both the perfusion-weighted and ventilation-weighted alveolar-to-mixed-arterial oxygen tension differences are strictly positive:

$$\bar{P}_A^{(V)} \ge \bar{P}_A > P_a.$$

**Proof sketch.** By Jensen's inequality for the strictly concave function $C$ on $I$ and strictly positive weights $w_i$ summing to $1$, $C_a = \sum_{i=1}^m w_i C(P_{A,i}) \le C(\bar{P}_A)$, with strict inequality unless all $P_{A,i}$ coincide, proving (1). Because $C$ is strictly increasing on $I$, $C^{-1}$ is strictly increasing, so $C(P_a) = C_a < C(\bar{P}_A)$ implies $P_a < \bar{P}_A$. From the mass-balance equation, each ratio satisfies $r_i = \phi(P_{A,i})$, where

$$\phi(P) := \frac{\kappa\,\bigl(C(P) - C_{\bar{v}\mathrm{O}_2}\bigr)}{P_{I\mathrm{O}_2} - P}.$$

On $I$, the numerator is positive and strictly increasing while the denominator is positive and strictly decreasing, so $\phi$ is strictly increasing; thus $(r_i)$ and $(P_{A,i})$ are comonotone. By Chebyshev's sum inequality with weights $w_i$, $\sum_i w_i r_i P_{A,i} \ge (\sum_i w_i r_i)(\sum_i w_i P_{A,i})$, and dividing by $\sum_i w_i r_i > 0$ gives $\bar{P}_A^{(V)} \ge \bar{P}_A > P_a$, proving (2).

## Depends on

- [Ventilation–perfusion mass-balance equation](ventilation-perfusion-ratio-mass-balance.md)
- [Oxygen–hemoglobin dissociation curve](../oxygen-hemoglobin-dissociation-curve.md)
- [Oxygen content of blood](../oxygen-content-of-blood.md)

## Proof depends on

- [Ventilation–perfusion mass-balance equation](ventilation-perfusion-ratio-mass-balance.md)
- [Oxygen content of blood](../oxygen-content-of-blood.md)

## Sources

- J. B. West, "Ventilation-perfusion inequality and overall gas exchange in computer models of the lung", *Respiration Physiology* 7(1) (1969), 88–110, <https://doi.org/10.1016/0034-5687(69)90071-1>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 14 (ventilation–perfusion inequality and dissociation-curve concavity), <https://doi.org/10.1007/978-0-387-79388-7>.
