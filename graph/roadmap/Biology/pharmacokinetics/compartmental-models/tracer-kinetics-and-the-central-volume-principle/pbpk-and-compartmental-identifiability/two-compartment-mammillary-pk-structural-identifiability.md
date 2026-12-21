# Structural identifiability of the two-compartment mammillary PK model

From central-compartment intravenous bolus dosing and continuous noise-free observation of central concentration, the two-compartment mammillary PK model is globally structurally identifiable when elimination occurs only from the central compartment, but structurally unidentifiable when peripheral elimination is also unknown.

**Theorem.** Consider the linear two-compartment mammillary system ([two-compartment generator](../../two-compartment-pharmacokinetics/pk2-generator.md)) augmented with central elimination $k_{10} > 0$, peripheral elimination $k_{20} \ge 0$, intercompartmental rates $k_{12}, k_{21} > 0$, central distribution volume $V_1 > 0$, central input $u(t)$, zero initial state $x(0) = 0$, and observed central plasma concentration $y(t) = x_1(t) / V_1$:

$$\dot{x}_1 = -(k_{10} + k_{12}) x_1 + k_{21} x_2 + u(t), \qquad \dot{x}_2 = k_{12} x_1 - (k_{21} + k_{20}) x_2.$$

Its Laplace transfer function $W(s) = \mathcal{L}\{y\}(s) / \mathcal{L}\{u\}(s)$ is the irreducible rational function

$$W(s) = \frac{s + (k_{21} + k_{20})}{V_1\,\bigl(s^2 + (k_{10} + k_{12} + k_{21} + k_{20}) s + k_{10}(k_{21} + k_{20}) + k_{12} k_{20}\bigr)}.$$

**1. (Global identifiability with central elimination only.)** When $k_{20} = 0$ is fixed, the four positive parameters $(V_1, k_{10}, k_{12}, k_{21})$ are globally structurally identifiable from $W(s)$ via the unique inversion of the four transfer-function invariants $c_0 = 1/V_1$, $c_1 = k_{21}$, $a_1 = k_{10} + k_{12} + k_{21}$, and $a_2 = k_{10} k_{21}$:

$$V_1 = \frac{1}{c_0}, \qquad k_{21} = c_1, \qquad k_{10} = \frac{a_2}{c_1}, \qquad k_{12} = a_1 - c_1 - \frac{a_2}{c_1}.$$

**2. (Structural unidentifiability with both leaks unknown.)** When $k_{20} > 0$ is also unknown, the five-parameter family $(V_1, k_{10}, k_{12}, k_{21}, k_{20}) \in \mathbb{R}_{>0}^5$ is structurally unidentifiable: writing $c_1 = k_{21} + k_{20}$, $a_1 = k_{10} + k_{12} + c_1$, and $a_2 = k_{10} c_1 + k_{12} k_{20}$, every $\tilde{k}_{20}$ in the open interval $(0,\, c_1 - \frac{c_1(a_1 - c_1) - a_2}{a_1 - c_1})$ with $\tilde{k}_{21} = c_1 - \tilde{k}_{20}$, $\tilde{k}_{12} = (c_1(a_1 - c_1) - a_2) / \tilde{k}_{21}$, and $\tilde{k}_{10} = a_1 - c_1 - \tilde{k}_{12}$ defines a distinct positive parameter vector yielding the exact same transfer function $W(s)$.

**Proof sketch.** Computing $W(s) = (1/V_1, 0)(s I_2 - A)^{-1}(1, 0)^\mathsf{T}$ gives the displayed rational function. Because $k_{12}, k_{21} > 0$, substituting $s = -(k_{21} + k_{20})$ into the denominator yields $-k_{12} k_{21} \ne 0$, so no pole–zero cancellation occurs. By the [transfer-function test for LTI structural identifiability](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md), two parameter sets produce identical outputs iff they share $(c_0, c_1, a_1, a_2)$. Setting $k_{20} = 0$ solves uniquely for $(V_1, k_{10}, k_{12}, k_{21})$, proving (1). For (2), $c_1(a_1 - c_1) - a_2 = k_{12} k_{21} > 0$, so for every $\tilde{k}_{20}$ strictly below $c_1 - k_{12} k_{21} / (k_{10} + k_{12})$ (note $k_{20}$ itself lies in this nonempty interval since $k_{10} > 0$), all three derived rates $\tilde{k}_{21}, \tilde{k}_{12}, \tilde{k}_{10}$ remain strictly positive and preserve $(c_0, c_1, a_1, a_2)$ identically (matching the leak-count obstruction of [identifiable bidirected-tree compartmental models](../../../../systems-biology/identifiability-and-inference/structural-identifiability-of-dynamical-models/identifiability-of-linear-compartmental-models/identifiable-bidirected-tree-and-directed-cycle-compartmental-models.md)).

## Depends on

- [Two-compartment generator](../../two-compartment-pharmacokinetics/pk2-generator.md)
- [Structural identifiability of LTI state-space structures from transfer-function invariants](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)

## Proof depends on

- [Two-compartment generator](../../two-compartment-pharmacokinetics/pk2-generator.md)
- [Structural identifiability of LTI state-space structures from transfer-function invariants](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)
- [Identifiable bidirected-tree and directed-cycle compartmental models](../../../../systems-biology/identifiability-and-inference/structural-identifiability-of-dynamical-models/identifiability-of-linear-compartmental-models/identifiable-bidirected-tree-and-directed-cycle-compartmental-models.md)

## Sources

- R. Bellman and K. J. Åström, "On structural identifiability", *Mathematical Biosciences* 7(3–4) (1970), 329–339, Section 4 (two-compartment transfer-function identifiability), <https://doi.org/10.1016/0025-5564(70)90132-X>.
- C. Cobelli and J. J. DiStefano III, "Parameter and structural identifiability concepts and ambiguities: a critical review and analysis", *American Journal of Physiology-Regulatory, Integrative and Comparative Physiology* 239(1) (1980), R7–R24, <https://doi.org/10.1152/ajpregu.1980.239.1.R7>.
