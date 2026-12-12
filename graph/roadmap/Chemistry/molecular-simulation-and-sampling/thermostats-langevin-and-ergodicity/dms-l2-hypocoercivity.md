# Dolbeault-Mouhot-Schmeiser L^2 Hypocoercivity

For linear kinetic equations whose collision operator is coercive on microscopic modes and whose transport is coercive on macroscopic modes, a modified $L^2$ entropy decays exponentially, giving explicit exponential convergence to equilibrium.

Let $\mathcal{H}$ be a real Hilbert space with inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$. Let $\mathsf{L}$ be a closed, densely defined, self-adjoint, nonpositive operator and $\mathsf{T}$ a closed, densely defined, skew-adjoint operator on $\mathcal{H}$, such that $\mathsf{L} - \mathsf{T}$ generates a strongly continuous contraction semigroup $(e^{t(\mathsf{L}-\mathsf{T})})_{t\ge 0}$; this semigroup solves $\partial_t f + \mathsf{T} f = \mathsf{L} f$. Let $\Pi$ be the orthogonal projection onto $\ker \mathsf{L}$. Assume there are constants $\lambda_m > 0$, $\lambda_M > 0$, $C_M > 0$ such that, for all $f$ in the relevant domains:

1. (microscopic coercivity) $-\langle \mathsf{L} f, f \rangle \ge \lambda_m \|(1-\Pi) f\|^2$;
2. (macroscopic coercivity) $\|\mathsf{T}\Pi f\|^2 \ge \lambda_M \|\Pi f\|^2$;
3. (parabolic macroscopic dynamics) $\Pi \mathsf{T} \Pi f = 0$;
4. (bounded auxiliary operators) $\|\mathsf{A}\mathsf{T}(1-\Pi) f\| + \|\mathsf{A}\mathsf{L} f\| \le C_M \|(1-\Pi)f\|$,

where

$$
\mathsf{A} = \left(1 + (\mathsf{T}\Pi)^*(\mathsf{T}\Pi)\right)^{-1} (\mathsf{T}\Pi)^* .
$$

For $\varepsilon \in (0,1)$ define the modified entropy $\mathsf{H}_\varepsilon[f] = \frac{1}{2}\|f\|^2 + \varepsilon \langle \mathsf{A} f, f \rangle$. Then $\|\mathsf{A} f\| \le \frac{1}{2}\|(1-\Pi) f\|$, so $\frac{1-\varepsilon}{2}\|f\|^2 \le \mathsf{H}_\varepsilon[f] \le \frac{1+\varepsilon}{2}\|f\|^2$, and there exist $\varepsilon \in (0,1)$, $\lambda > 0$ and $C \ge 1$, explicitly computable from $\lambda_m$, $\lambda_M$, $C_M$, such that for every $f_0 \in \mathcal{H}$ and $t \ge 0$,

$$
\mathsf{H}_\varepsilon\!\left[e^{t(\mathsf{L}-\mathsf{T})} f_0\right] \le e^{-2\lambda t}\, \mathsf{H}_\varepsilon[f_0], \qquad \left\| e^{t(\mathsf{L}-\mathsf{T})} f_0 \right\| \le C e^{-\lambda t}\|f_0\| .
$$

Application to the kinetic Fokker-Planck equation $\partial_t f + v\cdot\nabla_x f - \nabla V(x)\cdot\nabla_v f = \nabla_v \cdot (\nabla_v f + v f)$ on $\mathbb{R}^d \times \mathbb{R}^d$: take $F(x,v) = e^{-V(x) - |v|^2/2}$ with $\int e^{-V}dx = 1$ and $\mathcal{H} = \{ f : \int f^2 F^{-1} \, dx\, dv < \infty,\ \int f \, dx\, dv = 0\}$ with inner product $\langle f, g\rangle = \int f g F^{-1}\, dx\, dv$. If $V \in W^{2,\infty}_{\mathrm{loc}}(\mathbb{R}^d)$, the measure $e^{-V}dx$ satisfies a Poincare inequality, there are $\theta \in (0,1)$ and $c_0 \ge 0$ with $\Delta V \le \frac{\theta}{2}|\nabla V|^2 + \frac{c_0}{2}$, and there is $c_1 > 0$ with $|\nabla^2 V| \le c_1 (1 + |\nabla V|)$, then assumptions 1 to 4 hold, so solutions of zero mass decay exponentially in $L^2(F^{-1})$ with explicit rate.

## Context

This framework replaces the $H^1$ hypocoercivity of Villani by a purely $L^2$ argument with a single bounded auxiliary operator, giving explicit rates for Langevin dynamics, linear BGK and linear Boltzmann models. It is widely used to quantify convergence of stochastic thermostats.

## Depends on

None.

## Proof depends on

None.

## Expansion

The bound $\|\mathsf{A} f\| \le \frac{1}{2}\|(1-\Pi)f\|$ follows by writing $\mathsf{A} f = g$, solving $g + (\mathsf{T}\Pi)^*\mathsf{T}\Pi g = (\mathsf{T}\Pi)^* f$, and using assumption 3 to see that $\mathsf{A} = \mathsf{A}(1-\Pi)$. Differentiating the entropy gives $-\frac{d}{dt}\mathsf{H}_\varepsilon = -\langle \mathsf{L} f, f\rangle + \varepsilon\langle \mathsf{A}\mathsf{T}\Pi f, f\rangle - \varepsilon\langle \mathsf{A}\mathsf{T}(1-\Pi)f, f\rangle + \varepsilon\langle \mathsf{T}\mathsf{A} f, f\rangle + \varepsilon\langle \mathsf{A}\mathsf{L}f, f\rangle$. Assumption 2 gives the macroscopic dissipation $\langle \mathsf{A}\mathsf{T}\Pi f, f \rangle \ge \frac{\lambda_M}{1+\lambda_M}\|\Pi f\|^2$, assumptions 1 and 4 bound the remaining terms by $\|(1-\Pi)f\|\,\|f\|$, and choosing $\varepsilon$ small yields a Gronwall inequality. For the Fokker-Planck application one checks the assumptions using the Poincare inequality and elliptic regularity estimates for the macroscopic operator $(\mathsf{T}\Pi)^*\mathsf{T}\Pi$. Prerequisites include unbounded skew-adjoint operators, contraction semigroups and their domains, and weighted elliptic estimates.

## Sources

- [J. Dolbeault, C. Mouhot, C. Schmeiser, Hypocoercivity for linear kinetic equations conserving mass, Trans. Amer. Math. Soc. 367 (2015) 3807-3828](https://doi.org/10.1090/S0002-9947-2015-06012-7)
