# Existence, uniqueness and nonnegativity of the Fokker–Planck state

Let $\Omega$ be a [bounded Lipschitz domain](../../../../../../Analysis/partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
in the closed nonnegative orthant of $\mathbb R^4$. Use the [colon cancer–immune model coefficients](../../params.md)
with $k>0$ and $s>0$, positive dispersions $\sigma_j$ in every coordinate, final
time $T_f>0$ and positive dose bounds $D_1,D_2$. Fix an [admissible therapy](../../admissible-controls.md)
$U$, whose two components lie in $L^2(0,T_f)$ and whose values belong to the
[dose box](../../control-box.md) at every time in $[0,T_f]$. Let the initial
profile $f_0$ belong to [$H^1(\Omega)$](../../../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
and be nonnegative almost everywhere; no unit-mass condition is required.

Then there is a [weak state](../../is-state-solution.md) $f$ for $U$ and
$f_0$: a weak no-flux solution with [drift](../../drift.md) $F(x,U(t))$,
constant diagonal diffusion $\sigma_j^2/2$, square-integrable density and
weak spatial derivatives on $(0,T_f)\times\Omega$, and continuity in
$L^2(\Omega)$ on $[0,T_f]$. For every $t\in[0,T_f]$, $f(t)$ is nonnegative
almost everywhere in $\Omega$. For any other weak state $g$ with the same
$U$ and $f_0$, $g(t)=f(t)$ almost everywhere in $\Omega$ for each such $t$.

## Sources

- S. Roy and S. Pal, "Optimal Personalized Therapies in Colon Cancer Induced Immune Response using a Fokker-Planck Framework", *Mathematics and Computer Science*, Volume 2 (2023), 33–47, <https://doi.org/10.1002/9781119896715.ch3>; locators follow [arXiv:2209.03812v1](https://arxiv.org/abs/2209.03812v1), §3.2 and §3.3, Proposition 3.1.
