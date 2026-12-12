# L² stability of the Fokker–Planck state

Let $\Omega$ be a [bounded Lipschitz domain](../../../../../../Analysis/partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
in the closed nonnegative orthant of $\mathbb R^4$. Use the [colon cancer–immune model coefficients](../../params.md)
$P$ with $k>0$ and $s>0$, with all four dispersions $\sigma_j>0$ and dose
bounds $D_1,D_2>0$. For final time $T_f$, take an [admissible therapy](../../admissible-controls.md)
$U$, whose components lie in $L^2(0,T_f)$ and take values in the
[dose box](../../control-box.md) on $[0,T_f]$, and a [weak state](../../is-state-solution.md)
$f$ for $U$ with initial profile $f_0$. Thus $f$ uses the no-flux formulation
with [drift](../../drift.md) $F(x,U(t))$ and diagonal diffusion $\sigma_j^2/2$.

Let $S=\operatorname{diag}(\sigma_1,\ldots,\sigma_4)$ and let
$\|S^{-1}\|_2$ be the Euclidean operator norm of its inverse. Let $N$ be the
[drift supremum](../../drift-sup.md) over $x\in\Omega$ and doses in the box.
For every $t\in[0,T_f]$, using the extended $L^2$ norm on $\Omega$,

$$
\|f(t)\|_{L^2(\Omega)}
\le \|f_0\|_{L^2(\Omega)}\exp\bigl(\|S^{-1}\|_2^2 N^2t\bigr).
$$

There is no separate positivity hypothesis on $T_f$; the interval is empty
if $T_f<0$. The bound does not assume nonnegativity of the initial profile.

## Sources

- S. Roy and S. Pal, "Optimal Personalized Therapies in Colon Cancer Induced Immune Response using a Fokker-Planck Framework", *Mathematics and Computer Science*, Volume 2 (2023), 33–47, <https://doi.org/10.1002/9781119896715.ch3>; locators follow [arXiv:2209.03812v1](https://arxiv.org/abs/2209.03812v1), §3.2 and §3.3, Proposition 3.3 and Eq. (3.12). The drift uses the state and the dose, as in Eq. (3.7).
