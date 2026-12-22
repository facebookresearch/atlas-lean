# The bounded exterior-disc Dirichlet solution tends to the boundary mean

Let $a>0$, and let $g$ be real, continuous and $2\pi$-periodic. There is a unique bounded real harmonic function on $\{z\in\mathbb C: |z|>a\}$ continuous up to the boundary with $u(ae^{i\theta})=g(\theta)$. For $r>a$ it is

$$u(re^{i\theta})=\frac1{2\pi}\int_0^{2\pi}\frac{r^2-a^2}{r^2-2ar\cos(\theta-\phi)+a^2}\,g(\phi)\,d\phi.$$

As $r\to\infty$ this tends, uniformly in $\theta$, to $(2\pi)^{-1}\int_0^{2\pi}g(\phi)\,d\phi$. Thus boundedness is the condition at infinity; the limiting value cannot be prescribed independently of the circle data.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): the solution is twice continuously differentiable on $|z|>a$ with zero Laplacian.
- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md): the integral is normalized with respect to angle, so constant boundary data are reproduced.

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): let $v$ be the interior Poisson extension on the radius-$a$ disc of the reversed datum $g(-\phi)$. It is harmonic, continuous on the closed disc, and hence bounded.
- [Harmonic functions composed with holomorphic maps are harmonic](../comp-analytic-at.md): $z\mapsto a^2/z$ is holomorphic off zero and sends $re^{i\theta}$ to $(a^2/r)e^{-i\theta}$. Hence $u(z)=v(a^2/z)$ is harmonic outside the circle and takes the desired boundary data there.
- [Poisson Extension eq poisson Integral of mem ball](../poisson-integral-formula-on-a-disc/poisson-extension-eq-poisson-integral-of.md): evaluate the interior extension by its circle integral at the reciprocal point.
- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): insert $w=(a^2/r)e^{-i\theta}$ and replace the integration angle by its negative. Cancelling $a^2/r^2$ between numerator and denominator gives the displayed kernel. As $r\to\infty$ the reciprocal points approach zero in every direction; continuity of $v$ there gives uniform convergence to $v(0)$, where the circle kernel equals one.
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): for uniqueness let $w$ be the difference of two bounded solutions with the same data, $|w|\le M$. On $a<|z|<R$, compare $\pm w$ with the harmonic barrier $M\log(|z|/a)/\log(R/a)$, which is zero at $a$ and $M$ at $R$. The barrier is harmonic since its radial Laplacian is proportional to $(\log r)^{\prime\prime}+r^{-1}(\log r)^\prime=0$. The maximum principle bounds $|w(z)|$ by the barrier; sending $R$ to infinity at fixed $z$ gives $w(z)=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=239), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.11), p. 227 (bounded exterior modes); §6.4.2, (6.4.13)–(6.4.14), pp. 228–229 (interior Poisson formula). The exterior kernel and the far limit are posed as an exercise in Exercise 6.4.2(a)–(b), (6.4.16)–(6.4.20), pp. 229–230. The inversion and uniqueness arguments above verify the exterior claims for continuous data.
