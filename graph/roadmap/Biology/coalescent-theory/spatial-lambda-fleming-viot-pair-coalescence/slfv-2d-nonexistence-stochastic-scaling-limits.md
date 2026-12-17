# Non-existence of stochastic scaling limits for the spatial Lambda-Fleming-Viot process with selection in dimension at least two

Open problem: decide whether, in every dimension $d\ge2$, no choice of the scaling exponents makes the rescaled fixed-radius spatial $\Lambda$-Fleming–Viot process with selection converge to a limit whose martingale problem has a Laplacian term, a selection drift and a nonvanishing martingale term, the fixed-radius case of a conjecture of Etheridge, Véber and Yu.

**Process.** Fix $d\ge2$, a radius $R>0$ and constants $u\in(0,1]$, $\sigma>0$. The state at time $t$ is a measurable function $w_t:\mathbb{R}^d\to[0,1]$, the local frequency of type $0$ (the complementary frequency $1-w_t$ is type $1$). Neutral events $(t,x)$ form a Poisson point process with intensity $dt\otimes dx$; at such an event a parent location is drawn uniformly in the ball $B(x,R)$, its type is drawn according to the local frequency there, and in $B(x,R)$ a fraction $u_n$ of the population is replaced by offspring of that type. Selective events form an independent Poisson point process with intensity $s_n\,dt\otimes dx$; at such an event two potential parents are drawn independently in the same way, and the offspring are of type $0$ only if both potential parents are of type $0$, so that type $1$ is favored. The impact and the selection intensity are

$$u_n=\frac{u}{n^{\gamma}},\qquad s_n=\frac{\sigma}{n^{\delta}},\qquad \gamma,\delta>0,$$

and, for $\beta\ge0$, the rescaled density is

$$\bar w^{\,n}_t(x)=\frac{1}{V_R}\int_{B(n^{\beta}x,R)}w_{nt}(y)\,dy,$$

with $V_R$ the volume of a ball of radius $R$; time is scaled by $n$ and space by $n^{\beta}$. A density $w$ is identified with the measure $w(x)dx\,\delta_0(d\kappa)+(1-w(x))dx\,\delta_1(d\kappa)$ on $\mathbb{R}^d\times\{0,1\}$; $M_\lambda$ is the space of such measures with the vague topology, and $D_{M_\lambda}[0,\infty)$ the space of càdlàg paths in it with the Skorokhod topology.

**Question.** Decide whether, for every $d\ge2$, there are no $\beta\ge0$, $\gamma>0$ and $\delta>0$ for which $\bar w^{\,n}$ converges in distribution in $D_{M_\lambda}[0,\infty)$ to a process $w^\infty$ such that, for every $f\in C_c^\infty(\mathbb{R}^d)$,

$$\langle w^\infty_t,f\rangle-\langle w^\infty_0,f\rangle-\int_0^t\Bigl(a\langle w^\infty_s,\Delta f\rangle-b\langle w^\infty_s(1-w^\infty_s),f\rangle\Bigr)ds$$

is a martingale for some constants $a,b>0$ and is not identically zero.

## What would settle it

- A proof that for every $d\ge2$ and every $\beta\ge0$, $\gamma>0$, $\delta>0$, either $\bar w^{\,n}$ does not converge in distribution or its limit has a vanishing martingale part; or
- a dimension $d\ge2$ and exponents $(\beta,\gamma,\delta)$ for which $\bar w^{\,n}$ converges to such a limit with nonvanishing martingale part, with proof.

## Status

Status (as of 2026-12-12): Open problem as posed by Etheridge, Véber and Yu (2020, end of §4 of arXiv:1406.5884v4). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

For the fixed-radius case with $\beta=\gamma=1/3$ and $\delta=2/3$, the source proves (Theorem 1.11) that $\bar w^{\,n}$ converges to the stochastic Fisher–KPP equation when $d=1$ and to the deterministic Fisher–KPP equation when $d\ge2$. At the end of §4 it writes that, within this framework, "in more than one dimension it was not possible to find values for β, γ, δ such that the martingale problem characterising the limiting process [...] contains a Laplacian (or fractional Laplacian) term, a drift term due to the slight advantage of type 1 individuals and a martingale term", that this argument does not prove that other scalings fail, and: "we conjecture that such scalings do not exist, even in the case of α-stable radii". Barton, Etheridge and Véber (2010) introduced the spatial $\Lambda$-Fleming–Viot process, and Forien and Penington (2017) proved a central limit theorem for the fluctuations around the deterministic limit.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the fixed-radius spatial $\Lambda$-Fleming–Viot process with fecundity selection through its well-posed martingale problem (Etheridge, Véber and Yu 2020, Theorem 1.2), the parameter family $u_n=un^{-\gamma}$, $s_n=\sigma n^{-\delta}$, the rescaled densities $\bar w^{\,n}$, and the class of limits whose martingale problem has the displayed drift and a nonvanishing martingale part. It states the proposition that for $d\ge2$ no $(\beta,\gamma,\delta)$ yields convergence to a limit in this class.

## Sources

- Alison M. Etheridge, Amandine Véber and Feng Yu, "Rescaling limits of the spatial Lambda-Fleming-Viot process with selection", *Electronic Journal of Probability* 25 (2020), paper 120, 1–89. <https://doi.org/10.1214/20-EJP523>; locators §1.1 (the model and Theorem 1.2), §1.3 (Theorem 1.11) and §4 follow the preprint arXiv:1406.5884v4, <https://arxiv.org/abs/1406.5884v4>
- Nick Barton, Alison Etheridge and Amandine Véber, "A new model for evolution in a spatial continuum", *Electronic Journal of Probability* 15 (2010), 162–216. <https://doi.org/10.1214/EJP.v15-741>
- Raphaël Forien and Sarah Penington, "A central limit theorem for the spatial Λ-Fleming-Viot process with selection", *Electronic Journal of Probability* 22 (2017), 1–68. <https://doi.org/10.1214/16-EJP20>
