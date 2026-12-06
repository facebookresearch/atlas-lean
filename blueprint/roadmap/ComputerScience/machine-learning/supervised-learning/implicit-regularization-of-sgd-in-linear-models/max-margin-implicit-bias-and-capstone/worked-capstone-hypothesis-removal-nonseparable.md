# Hypothesis-removal checks for the two-point logistic capstone

Breaking linear separability in the two-point capstone separates quasi-separation (where gradient flow still diverges without a finite minimizer) from strict overlap via $x_3 = (0,-1), y_3 = +1$ (where flow converges to the unique finite minimizer $(0, \log 2)$).

Start from the two-point separable dataset $S = \{((1, 1), +1), ((1, -1), -1)\}$ and consider three explicit perturbations that break complete linear separability.

1. **Adding $x_3 = (0, 0)$ with $y_3 = +1$ (quasi-separable; still diverges).** Because $y_3 \langle w, x_3 \rangle = 0$ identically, the logistic loss is $\mathcal{L}_0(w) = \mathcal{L}(w) + \log 2$. Complete linear separability fails, yet $(0, 1)$ satisfies $y_i \langle w, x_i \rangle \ge 0$ for all three points, so the dataset is quasi-separable: $\inf_w \mathcal{L}_0(w) = \log 2$ is never attained at a finite $w$, and gradient flow from $(0, 0)$ has the identical diverging trajectory $w(t) = (0, w_2(t)) \to (0, +\infty)$.

2. **Duplicating $x_1 = (1, 1)$ with flipped label $y_3 = -1$ (quasi-separable; decomposes into bounded plus diverging).** In the rotated coordinates $u = w_1 + w_2$ and $v = -w_1 + w_2$, the loss decouples as

    $$
    \mathcal{L}_{\mathrm{flip}}(w) = \log(1 + e^{-u}) + \log(1 + e^{u}) + \log(1 + e^{-v}).
    $$

    The first pair is strictly convex in $u$ with unique minimum $2 \log 2$ at $u = 0$, while $\log(1 + e^{-v}) \to 0$ as $v \to +\infty$. Hence $\inf_w \mathcal{L}_{\mathrm{flip}}(w) = 2 \log 2$ is not attained at any finite $w$, and gradient flow from $(0, 0)$ keeps $u(t) = 0$ while sending $v(t) \to +\infty$, diverging along $(-1/\sqrt{2}, 1/\sqrt{2})$.

3. **Adding $x_3 = (0, -1)$ with $y_3 = +1$ (strict overlap; unique finite minimizer).** Here $\frac{1}{4}(1, 1) + \frac{1}{4}(-1, 1) + \frac{1}{2}(0, -1) = (0, 0)$, so $0 \in \operatorname{int}(\operatorname{conv}\{y_i x_i\})$ and the dataset has strict overlap. The logistic loss

    $$
    \mathcal{L}_{\mathrm{ov}}(w_1, w_2) = \log\bigl(1 + e^{-(w_1+w_2)}\bigr) + \log\bigl(1 + e^{w_1-w_2}\bigr) + \log\bigl(1 + e^{w_2}\bigr)
    $$

    is strictly convex and coercive, with unique finite minimizer $w^* = (0, \log 2)$ (solving $-2/(1 + e^{w_2}) + e^{w_2}/(1 + e^{w_2}) = 0$) and minimum value $\mathcal{L}_{\mathrm{ov}}(w^*) = 2\log(3/2) + \log 3 = \log(27/4)$. Gradient flow from $(0, 0)$ remains on $w_1(t) = 0$ and converges to the finite point $(0, \log 2)$, so $\|w(t)\|_2 \not\to \infty$ and max-margin directional divergence fails. (Similarly, duplicating both $x_1$ with $-1$ and $x_2$ with $+1$ yields strict overlap with unique finite minimizer $(0, 0)$.)

## Depends on

- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Albert–Anderson criterion for finite logistic-loss minimizers](logistic-loss-finite-minimizer-iff-overlap.md)
- [Symmetry reduction and closed-form flow for the two-point logistic capstone](worked-capstone-two-point-logistic-symmetry.md)

## Proof depends on

- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)
- [Albert–Anderson criterion for finite logistic-loss minimizers](logistic-loss-finite-minimizer-iff-overlap.md)
- [Symmetry reduction and closed-form flow for the two-point logistic capstone](worked-capstone-two-point-logistic-symmetry.md)

## Sources

- A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic regression models*, Biometrika 71(1) (1984), 1–10, Theorems 1–3. <https://doi.org/10.1093/biomet/71.1.1>
- Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 1772–1798, Section 2 and Theorem 2. <https://proceedings.mlr.press/v99/ji19a.html>
