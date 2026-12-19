# Fourier coefficients from an integrable right derivative

Let $a<b$ be real numbers and put $T=b-a$. For a complex-valued function $h$ on $\mathbb R$ integrable on $[a,b]$ and $k\in\mathbb Z$, write

$$c_k(h)=\frac1T\int_a^b e^{-2\pi i k x/T} h(x)\,dx.$$

Let $g,d:\mathbb R\to\mathbb C$. Suppose $g$ is continuous on $[a,b]$, its right derivative at every $x\in(a,b)$ is $d(x)$, and $d$ is Lebesgue integrable on $[a,b]$. For every nonzero integer $k$,

$$c_k(g)=\frac{e^{-2\pi i k a/T}\bigl(g(b)-g(a)\bigr)-T c_k(d)}{-2\pi i k}.$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`fourierCoeffOn_of_hasDeriv_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L566) (identity), [`fourierCoeffOn_eq_integral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L355) (coefficient normalization) and [`fourier_coe_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L131) (character on a real argument).
