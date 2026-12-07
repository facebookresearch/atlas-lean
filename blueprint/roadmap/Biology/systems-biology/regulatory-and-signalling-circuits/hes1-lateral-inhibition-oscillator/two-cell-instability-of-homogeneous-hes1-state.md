# Two-cell instability of homogeneous Hes1 state

This page asks when the homogeneous stationary state of the reduced Hes1/Delta cell model loses stability in the simplest spatial setting: two cells coupled to each other with periodic boundary conditions, where a small difference between the two cells may grow or decay.

**Reduced model.** After quasi-steady-state reduction of a five-variable Hes1/Notch/Delta/Ngn2 cell model, each cell carries a Hes1-type variable $x$ and a Delta-type signal $y$, coupled to neighbours through the mean incoming signal $\langle y_{\mathrm{in}}\rangle$:

$$
\dot x = \frac{\langle y_{\mathrm{in}}\rangle}{a + x^k} - x =: \langle y_{\mathrm{in}}\rangle f(x) - x, \qquad \dot y = v\Bigl(\frac{1}{1 + bx^h} - y\Bigr) =: v\bigl(g(x) - y\bigr),
$$

with $a, b, v > 0$ and Hill exponents $k, h \ge 1$. Thus $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + bx^h)$, and $f'$, $g'$ denote their derivatives. Neighbour signal activates $x$ (Notch activation of Hes1), and $x$ represses the cell's own signal (Hes1 repression of Delta via Ngn2).

**Two-cell system.** With two cells coupled to each other under periodic boundary conditions, each cell's incoming signal is the other cell's signal: $\dot x_1 = y_2 f(x_1) - x_1$, $\dot y_1 = v(g(x_1) - y_1)$, $\dot x_2 = y_1 f(x_2) - x_2$, $\dot y_2 = v(g(x_2) - y_2)$. Its homogeneous stationary solution has both cells equal to $(\bar x_0, \bar y)$, where $\bar x_0 \in (0,1)$ is the unique solution of $\bar x_0 = f(\bar x_0)\,g(\bar x_0)$ and $\bar y = g(\bar x_0)$.

**Proposition.** For two cells coupled to each other with periodic boundary conditions, the homogeneous stationary solution of the reduced system is unstable iff
$$
f(\bar x_0)\,g'(\bar x_0) - f'(\bar x_0)\,g(\bar x_0) < -1 .
$$

When this holds, small differences between the cells grow into an alternating high/low Hes1 pattern (lateral inhibition), the mechanism behind salt-and-pepper fate decisions in the neural tube.

## Expansion

At the homogeneous state $\bar y = g(\bar x_0)$ and $\bar y f(\bar x_0) = \bar x_0$. Linearizing the two-cell system and splitting into the in-phase mode (both cells equal) and the anti-phase mode (opposite perturbations), the in-phase block is always stable, while the anti-phase block $\begin{pmatrix}\bar y f'(\bar x_0) - 1 & -f(\bar x_0)\\ v g'(\bar x_0) & -v\end{pmatrix}$ has negative trace and determinant $v\bigl(1 - \bar y f'(\bar x_0) + f(\bar x_0)g'(\bar x_0)\bigr)$; using $\bar y = g(\bar x_0)$ the determinant becomes negative, giving a real positive eigenvalue, exactly when $f g' - f' g < -1$. Since $f' < 0$, the term $-gf'$ is positive, so the inequality needs $fg'$ strongly negative, i.e. steep repression of the signal.

## Sources

- G. Menz, S. Engblom, "Modelling Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach", *Bulletin of Mathematical Biology* 87(6) (2025), 74, proposition on two-cell instability of the homogeneous solution (prop:hom_unstable1D) in the stability appendix, <https://doi.org/10.1007/s11538-025-01447-9> (preprint arXiv:2411.09721).
