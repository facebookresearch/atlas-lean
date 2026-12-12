# Optimal combination therapy via Fokker-Planck control of colon cancer immune dynamics

Consider the [colon cancer–immune drift](../../drift.md) for the state
$x=(T,N,L,C)$: tumour cells, natural killer cells, cytotoxic CD8$^+$ T cells,
and other lymphocytes. Use the [model coefficients](../../params.md) with
$k>0$ and $s>0$, where $k$ is the recruitment half-saturation and $s$ is the
saturation constant of the [ratio-dependent killing rate](../../kill-rate.md).
Take a [bounded Lipschitz domain](../../../../../../Analysis/partial-differential-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
$\Omega$ contained in the closed nonnegative orthant of $\mathbb R^4$,
positive dispersions $\sigma_j>0$ for all four coordinates, and a final time
$T_f>0$.

For positive dose bounds $D_1,D_2$, an [admissible therapy](../../admissible-controls.md)
is a map $U=(u_1,u_2):\mathbb R\to\mathbb R^2$ with components in
$L^2(0,T_f)$, taking values in the [dose box](../../control-box.md)
$[0,D_1]\times[0,D_2]$ at every time of $[0,T_f]$. Its values outside that
interval are unconstrained. A [state for $U$](../../is-state-solution.md) is a
[weak no-flux solution](../../../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/is-no-flux-weak-solution.md)
with drift $F(x,U(t))$, diagonal diffusion coefficients $\sigma_j^2/2$ and
initial profile $f_0$. In this formulation the density is continuous in time
in $L^2(\Omega)$; the density and its spatial weak derivatives are
square-integrable on the space–time cylinder. The integral identity uses test functions that
need not vanish on the boundary.

Let the initial profile $f_0$ belong to [the Sobolev space $H^1(\Omega)$](../../../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)
and be nonnegative almost everywhere; unit mass is not a hypothesis here.
On the [cylinder](../../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/cylinder.md)
$Q=(0,T_f)\times\Omega$, take a target $f_\star\in L^2(Q)$, a real tracking
weight $\alpha_{\rm cost}$, and weights $\nu_1,\nu_2\ge 0$. The
[tracking cost](../../cost-2.md) is the sum of the squared $L^2(Q)$ tracking
error weighted by $\alpha_{\rm cost}/2$ and the two squared $L^2(0,T_f)$
dose costs weighted by $\nu_1/2$ and $\nu_2/2$, respectively.

There exist an admissible $U_{\rm opt}$ and its weak state
$f_{\rm opt}$, [continuous in $H^1(\Omega)$ on $[0,T_f]$](../../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-csobolev.md),
such that $J(f_{\rm opt},U_{\rm opt})\le J(g,U)$ for every admissible $U$
and every weak state $g$ for that $U$ with the same initial profile.

## Remarks

The supporting results have their own pages: [well-posedness and nonnegativity](existence-uniqueness-and-nonnegativity-of-the-fokker-planck-state.md),
[conservation of mass](../../../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/integral-eq-integral-initial.md),
and [$L^2$ stability](l2-stability-of-the-fokker-planck-state.md).

The source's claims beyond the statement above. In §3.2, after (3.6), Roy and
Pal write: “We now describe the PDF of the stochastic process (3.6), confined
in a Lipschitz domain $\Omega$, by virtue of a reflecting barrier on
$\partial\Omega$.” They continue: “Thus, the PDF of $X(t)$ evolves through the
following Fokker-Planck (FP) equations”. The linked statement uses the weak
PDE; it does not assert a correspondence with a reflected stochastic process.

## Sources

- S. Roy and S. Pal, "Optimal Personalized Therapies in Colon Cancer Induced Immune Response using a Fokker-Planck Framework", *Mathematics and Computer Science*, Volume 2 (2023), 33–47, <https://doi.org/10.1002/9781119896715.ch3>.
- S. Roy and S. Pal, [arXiv:2209.03812v1](https://arxiv.org/abs/2209.03812v1), §3.2, Eqs. (3.5)–(3.11), and §3.3, Theorem 3.1. Equation and theorem numbers follow this version.
