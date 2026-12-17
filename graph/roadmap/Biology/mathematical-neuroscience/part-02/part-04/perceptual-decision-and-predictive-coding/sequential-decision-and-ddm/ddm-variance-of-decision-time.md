# Decision-time variance of the unbiased two-boundary Wiener DDM

Differentiating the unbiased Wiener drift–diffusion Laplace transform twice at zero yields an exact closed-form decision-time variance that reduces smoothly to $a^4 / (24 s^4)$ in the zero-drift limit.

**Theorem.** For the unbiased two-boundary Wiener diffusion decision process ($z = a/2$, $a > 0$, $s > 0$) with decision time $T$:

1. For every nonzero drift $v \ne 0$, writing $\tilde{z} = va / (2s^2)$, the exact variance of $T$ is

    $$
    \operatorname{Var}(T) = \frac{s^4}{v^4}\bigl(\tilde{z}\tanh\tilde{z} - \tilde{z}^2\operatorname{sech}^2\tilde{z}\bigr) = \frac{a s^2}{2 v^3}\bigl(\tanh\tilde{z} - \tilde{z}\operatorname{sech}^2\tilde{z}\bigr) > 0.
    $$

2. In the zero-drift limit $v \to 0$ (and directly at $v = 0$), the variance equals

    $$
    \lim_{v \to 0} \operatorname{Var}(T) = \operatorname{Var}_{v=0}(T) = \frac{a^4}{24\, s^4}.
    $$

**Derivation.** For $v \ne 0$, from the unbiased Laplace transform $L(\theta) = \cosh(\tilde{z}) / \cosh(u(\theta))$ with $u(\theta) = \tilde{z}\sqrt{1 + 2\theta s^2 / v^2}$, the cumulant generating function is $\psi(\theta) = \ln\cosh(\tilde{z}) - \ln\cosh(u(\theta))$. Differentiating once gives $-\psi'(0) = \mathbb{E}[T]$, and differentiating a second time gives $\operatorname{Var}(T) = \psi''(0)$ matching part 1. Using the small-$\tilde{z}$ expansion

$$
\tilde{z}\tanh\tilde{z} - \tilde{z}^2\operatorname{sech}^2\tilde{z} = \frac{2}{3}\tilde{z}^4 + O(\tilde{z}^6)
$$

as $\tilde{z} \to 0$ gives the $v \to 0$ limit $a^4/(24 s^4)$. Directly at $v = 0$, the Laplace transform reduces to $L_0(\theta) = 1 / \cosh(a\sqrt{2\theta} / (2s))$, whose cumulant expansion $-\ln\cosh(w) = -w^2/2 + w^4/12 - \dots$ at $w = a\sqrt{2\theta}/(2s)$ directly yields $\mathbb{E}_{v=0}[T] = a^2/(4s^2)$ and $\operatorname{Var}_{v=0}(T) = a^4/(24 s^4)$.

## Depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)

## Proof depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)

## Sources

- R. P. P. P. Grasman, E.-J. Wagenmakers, and H. L. J. van der Maas, "On the mean and variance of response times under the diffusion model with an application to parameter estimation," *Journal of Mathematical Psychology* 53(2) (2009), 55–68, §3.1, Eq. (6). <https://doi.org/10.1016/j.jmp.2009.01.006>
- D. R. Cox and H. D. Miller, *The Theory of Stochastic Processes*, Methuen, 1965, Ch. 5, §5.8.
