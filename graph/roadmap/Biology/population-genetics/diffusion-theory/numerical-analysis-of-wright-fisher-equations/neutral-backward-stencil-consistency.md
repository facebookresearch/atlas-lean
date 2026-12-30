# Consistency of the neutral Wright–Fisher stencil up to the absorbing boundaries

Let $L_0$ be the neutral Wright–Fisher generator. Let $u,f:[0,1]\to\mathbb R$ be continuous, with $u$ twice continuously differentiable on $(0,1)$ and

$$
-L_0u(x)=-\tfrac12 x(1-x)u''(x)=f(x)\qquad(0<x<1).
$$

For an integer $n\ge 2$, set $h=1/n$, $x_i=ih$ and $v_i=u(x_i)$ for $0\le i\le n$. Use the exact endpoint values. For $1\le i<n$ define the interior residual

$$
r_i=\frac{i(n-i)}2(2v_i-v_{i-1}-v_{i+1})-f(x_i).
$$

Write $M=\max_{[0,1]}|f|$ and $\omega_f(h)=\max\{|f(s)-f(t)|:s,t\in[0,1],\ |s-t|\le h\}$. Then

$$
\|r\|_{1,h}:=h\sum_{i=1}^{n-1}|r_i|\le \omega_f(h)+hM\longrightarrow 0
\qquad(n\to\infty).
$$

The two outermost residuals satisfy

$$
\lim_{n\to\infty}(r_1,r_{n-1})=(2\log 2-1)\bigl(f(0),f(1)\bigr),
$$

where $\log$ denotes the natural logarithm.

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)

## Proof depends on

- [Kimura–Ohta mean absorption time of a neutral allele](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time.md)
- [The neutral mean absorption time solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-mean-absorption-time.md)
- [Neutral mean absorption time vanishes at frequency zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time-zero.md)
- [Neutral mean absorption time vanishes at frequency one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time-one.md)

## Sources

The residual bound and boundary limits are derived here. The generator and time conventions are those of `MathlibExt.Biology.PopulationGenetics.Diffusion.generator` and `MathlibExt.Biology.PopulationGenetics.Diffusion.meanAbsorptionTime`.

## Expansion

The mass and endpoint limits of the discrete curvature of the neutral mean absorption time.
