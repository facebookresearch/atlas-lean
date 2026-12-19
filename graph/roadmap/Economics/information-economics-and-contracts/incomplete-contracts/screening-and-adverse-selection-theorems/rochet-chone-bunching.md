# Rochet–Choné ironing, sweeping and generic bunching

In multidimensional screening the optimal allocation splits the type space into an excluded region, a bunching region where distinct types receive the same bundle, and a separating region; bunching cannot be ruled out by regularity assumptions and is characterized by a sweeping condition.

**Setting.** Types $\theta$ lie in a compact convex set $\Theta\subset\mathbb{R}^n_+$, $n\ge2$, with nonempty interior and outward normal $\nu$ on the boundary, distributed with a continuously differentiable density $f>0$. A consumer gets $\theta\cdot q-T(q)$ for $q\in\mathbb{R}^n_+$, the outside option is $0$, and the cost $C$ is continuously differentiable, strictly convex, and superlinear on $\mathbb R^n_+$, with $C(0)=0$. Interpret the first variation weakly; use the displayed classical equation and natural boundary condition only where the optimizer and boundary are smooth and the inequality constraints are inactive. Indirect utilities $U$ range over convex functions with $\nabla U\ge0$ and $U\ge0$, the allocation being $q=\nabla U$. Profit is

$$
\Pi(U)=\int_\Theta\big(\theta\cdot\nabla U(\theta)-U(\theta)-C(\nabla U(\theta))\big)f(\theta)\,d\theta.
$$

**Theorem (Rochet and Choné 1998).** The problem has a unique solution $U^*$, and $\Theta$ is partitioned into the exclusion region $\Theta_0=\{U^*=0\}$, a bunching region $\Theta_1$ of types sharing their bundle with a segment of other types, and a separating region $\Theta_2$. On the interior of $\Theta_2$,

$$
\operatorname{div}\Big(f(\theta)\big(\nabla C(\nabla U^*(\theta))-\theta\big)\Big)=f(\theta),
$$

with $(\nabla C(\nabla U^*)-\theta)\cdot\nu=0$ on $\partial\Theta\cap\overline{\Theta_2}$ (no distortion at the boundary). The function $U^*$ is optimal if and only if the first variation $\int h\,d\mu_{U^*}\le0$ for every direction $h$ keeping $U^*+\varepsilon h$ admissible for small $\varepsilon>0$, where $\mu_{U^*}$ is the measure representing the derivative of $\Pi$; on bunches this is the sweeping condition. In the example $\Theta=[a,a+1]^2$, $a\ge0$, with uniform $f$ and $C(q)=\frac12|q|^2$, both $\Theta_0$ and $\Theta_1$ have positive measure.

## Expansion

- Prove existence and uniqueness by strict concavity of $\Pi$ in $\nabla U$ and compactness of the admissible convex functions.
- Derive the Euler–Lagrange equation and natural boundary condition on the separating region.
- Translate the convexity constraint into the sweeping condition on bunches. In the square example, distinguish the variational characterization from the inconsistent straight upper bunching boundary of the original ansatz; see [McCann and Zhang, Comment on ‘Ironing, sweeping and multidimensional screening’](https://arxiv.org/html/2311.13012v2).

## Depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)
- [Armstrong generic exclusion in multiproduct nonlinear pricing](armstrong-multiproduct-exclusion.md)

## Proof depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)
- [Armstrong generic exclusion in multiproduct nonlinear pricing](armstrong-multiproduct-exclusion.md)

## Sources

- [Rochet and Choné (1998), Ironing, Sweeping, and Multidimensional Screening, Econometrica 66](https://doi.org/10.2307/2999574)
