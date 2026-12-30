# Finite-difference schemes for the backward equation

Consider the backward equation for hitting probabilities and additive functionals of the neutral Wright–Fisher diffusion with generator $L_0$. Let $u,f:[0,1]\to\mathbb R$ be continuous, with $u$ twice continuously differentiable on $(0,1)$ and

$$
-L_0u(x)=-\tfrac12 x(1-x)u''(x)=f(x)\qquad(0<x<1).
$$

For each integer $n\ge 2$, set $h=1/n$ and $x_i=ih$ for $0\le i\le n$. Let $U\in\mathbb R^{n+1}$ solve the centered three-point scheme with Dirichlet values at the two degenerate endpoints:

$$
U_0=u(0),\qquad U_n=u(1),\qquad
\frac{i(n-i)}2(2U_i-U_{i-1}-U_{i+1})=f(x_i)\quad(1\le i<n).
$$

Write $M=\max_{[0,1]}|f|$ and $\omega_f(h)=\max\{|f(s)-f(t)|:s,t\in[0,1],\ |s-t|\le h\}$. The grid error $e_i=u(x_i)-U_i$ satisfies

$$
\|e\|_\infty:=\max_{0\le i\le n}|e_i|\le 2\omega_f(h)+2hM\longrightarrow 0
\qquad(n\to\infty).
$$

For the neutral fixation probability $u(x)=x$ with $f=0$, the grid error is zero. For the neutral mean absorption time

$$
u(x)=-2\bigl(x\log x+(1-x)\log(1-x)\bigr),\qquad f=1,
$$

with natural logarithms and $0\log 0=0$, one has $0\le e_i\le h$ at every node and

$$
\lim_{n\to\infty} n\|e\|_\infty=1.
$$

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Kimura–Ohta mean absorption time of a neutral allele](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time.md)

## Proof depends on

- [Consistency of the neutral Wright–Fisher stencil up to the absorbing boundaries](neutral-backward-stencil-consistency.md)
- [Sharp stability of the neutral Wright–Fisher Dirichlet scheme](neutral-backward-scheme-stability.md)
- [Neutral fixation probability equals the initial frequency](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [The neutral mean absorption time solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-mean-absorption-time.md)
- [Mean absorption time as a sojourn integral](../sojourn-times-of-the-wright-fisher-diffusion/integral-neutral-green.md)
- [A trapezoid estimate by the increasing part of the derivative](../../../../Analysis/asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/trapezoidal-error-le-sub-div-eight.md)

## Sources

The grid convergence and error bounds are derived here. The generator convention is that of `MathlibExt.Biology.PopulationGenetics.Diffusion.generator`. The reference for the original research target is:

- T. Maruyama, *Stochastic Problems in Population Genetics*, Lecture Notes in Biomathematics 17, Springer (1977), <https://doi.org/10.1007/978-3-642-93065-2>, Chapter 6.

## Expansion

The two-sided quadrature error for the neutral Green function at interior grid points.
