# COS pricing formula

Consider a European option with maturity $T$, valued at time $t_0$ with $\Delta t = T - t_0$ and interest rate $r$, whose
payoff $v(y, T)$ is a function of a scaled log-asset price $y$ at maturity, and let $\varphi(\omega; x) = \int_{\mathbb{R}}
e^{i\omega y}f(y \mid x)\,dy$ be the [characteristic function](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md) of the conditional density $f(\cdot \mid x)$ of $y$ given the
present state $x$, so that the risk-neutral value is $v(x, t_0) = e^{-r\Delta t}\int_{\mathbb{R}} v(y, T)f(y \mid x)\,dy$.
For a truncation interval $[a, b]$ and an integer $N \ge 1$, let

$$
V_k = \frac{2}{b - a}\int_a^b v(y, T)\cos\Bigl(k\pi\frac{y - a}{b - a}\Bigr)dy,\qquad k = 0, 1, \dots, N - 1,
$$

be the cosine coefficients of the payoff on $[a, b]$. The *COS approximation* of $v(x, t_0)$ is

$$
v_3(x, t_0) = e^{-r\Delta t}\sum_{k=0}^{N-1}{}'\operatorname{Re}\Bigl\{\varphi\Bigl(\frac{k\pi}{b - a}; x\Bigr)e^{-ik\pi\frac{a}{b-a}}\Bigr\}V_k,
$$

where $\sum'$ weights the term $k = 0$ by one half. It arises from three approximations: truncating the integral to
$[a, b]$; replacing $f(\cdot \mid x)$ on $[a, b]$ by its cosine series truncated after $N$ terms; and replacing the cosine
coefficients $A_k(x)$ $= \frac{2}{b-a}\int_a^b f(y \mid x)\cos(k\pi\frac{y-a}{b-a})\,dy$ by

$$
F_k(x) = \frac{2}{b-a}\operatorname{Re}\{\varphi(\frac{k\pi}{b-a}; x)e^{-ik\pi a/(b-a)}\},
$$

which equals $A_k(x)$ when
$\varphi$ is replaced by the transform of the density restricted to $[a, b]$. When
$\varphi(\omega; x) = \varphi_{\mathrm{levy}}(\omega)e^{i\omega x}$, as for exponential Lévy models with $x = \ln(S_0/K)$ and
$y = \ln(S_T/K)$, the formula becomes

$$
e^{-r\Delta t}\sum_{k=0}^{N-1}{}'\operatorname{Re}\{\varphi_{\mathrm{levy}}(\frac{k\pi}{b-a})e^{ik\pi\frac{x-a}{b-a}}\}V_k.
$$

## Depends on

- [Characteristic function of a random variable](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

None. The assertions are direct computations: $F_k(x) = A_k(x)$ when $\varphi$ is replaced by the transform of $f(\cdot \mid x)$ restricted to $[a, b]$, by the definition of $A_k$; and the Lévy form follows by substituting $\varphi = \varphi_{\mathrm{levy}}(\omega)e^{i\omega x}$.

## Sources

- F. Fang and C. W. Oosterlee, "A novel pricing method for European options based on Fourier-cosine series expansions", *SIAM Journal on Scientific Computing* 31(2):826–848, 2009, <https://doi.org/10.1137/080718061>, Section 2.1 (cosine expansions (4)–(11), in particular (8) and (9)) and Section 3 (the risk-neutral formula (1), the approximations (12)–(18) and the COS formula (19)); Section 3.3, equations (27)–(28), for the Lévy form.
