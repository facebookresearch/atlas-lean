# Cauchy's theorem for a parallelogram

Let $\Omega \subseteq \mathbb{C}$ be open,
$f : \mathbb{C} \to \mathbb{C}$ complex differentiable on $\Omega$, and
$z_0, \omega_1, \omega_2 \in \mathbb{C}$ with $\operatorname{Im}(\omega_2/\omega_1) \ne 0$, such
that the closed parallelogram $\{z_0 + t_1\omega_1 + t_2\omega_2 : 0 \le t_1, t_2 \le 1\}$ lies in
$\Omega$. Then `parallelogramBoundaryIntegral f z₀ ω₁ ω₂ = 0`.

The proof applies Cauchy's theorem for a path homologous to zero
(`Complex.curveIntegral_eq_zero_of_differentiableOn`) to `parallelogramPath z₀ ω₁ ω₂`: its winding
number vanishes off the closed parallelogram, whose complement is the unbounded component of the
complement of the path.
