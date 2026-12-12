# Persistence and one-species extinction in the obligate–facultative social parasite model

For host density $x_1$ and parasite density $x_2$, consider

$$
\begin{aligned}
\dot x_1&=x_1\Big[r_1\Big(1-\frac{x_1}{K_1}\Big)-\frac{a\,x_2}{1+h\,a\,x_1}\Big],\\
\dot x_2&=x_2\Big[\frac{e\,a\,x_1}{1+h\,a\,x_1}-d+r_2\Big(1-\frac{x_2}{K_2}\Big)\Big],
\end{aligned}
$$

with $r_1,K_1,K_2,a,h,e>0$, $r_2\ge0$, $d\ge0$. Here $a$ is parasitism efficiency, $h$ handling time, $e$ conversion efficiency, and $d$ the parasite death rate from searching for and attacking hosts. The parasite is **obligate** if $d>r_2$ (it dies out without this host) and **facultative** if $d<r_2$.

**Boundary equilibria.** Let $\rho=\frac{eaK_1}{1+ahK_1}-d+r_2$ be the parasite's invasion rate at the host-only equilibrium. $E_{00}=(0,0)$ is a saddle if $r_2<d$ and a source if $r_2>d$. $E_{10}=(K_1,0)$ is locally asymptotically stable (relative to the closed quadrant) if $\rho<0$ and a saddle if $\rho>0$. If $r_2>d$, $E_{01}=\big(0,K_2(1-d/r_2)\big)$ exists; it is locally asymptotically stable if $\frac{r_1}{a}<K_2\big(1-\frac d{r_2}\big)$ and a saddle if $\frac{r_1}{a}>K_2\big(1-\frac d{r_2}\big)$.

**Theorem (persistence).** The host is uniformly persistent (there is $\delta>0$ such that every solution starting in the open quadrant eventually has host density at least $\delta$) if $d>r_2$, or $d<r_2$ and $\frac{r_1}{a}>K_2\big(1-\frac{d}{r_2}\big)$. The parasite is uniformly persistent if $\rho>0$. The system is permanent (there are $0<\delta\le M$ such that every solution starting in the open quadrant is eventually in $[\delta,M]^2$) if either

$$
\rho>0\ \text{and}\ d>r_2\qquad\text{or}\qquad d<r_2\ \text{and}\ \frac{r_1}{a}>K_2\Big(1-\frac{d}{r_2}\Big) .
$$

**Theorem (global extinction of one species).** If $\rho<0$, the host-only equilibrium $(K_1,0)$ attracts every solution with positive host density (the parasite dies out). If $d<r_2$, $\frac{r_1}{a}<K_2\big(1-\frac d{r_2}\big)$ and one of

1. $a^2K_1K_2\big(h(r_2-d)+e\big)>\frac{r_1r_2(ahK_1+1)^2}{3}$, or
2. $K_1<\frac{1}{ah}$, or
3. $K_1>\frac{1}{ah}$ and $\frac{r_1(1+ahK_1)^2}{4a^2hK_1K_2}<1-\frac{d}{r_2}$

holds, the parasite-only equilibrium $\big(0,K_2(1-d/r_2)\big)$ attracts every solution with positive parasite density (the host dies out). There are at most three interior equilibria.

Condition 1 is the criterion $c_1>c_2^2/(3c_3)$ proved in the source's Theorem 3.2, case 3(b), expanded in the parameters (the expansion printed in the source's Theorem 3.3 and Table 2 differs; see <https://github.com/facebookresearch/atlas-lean/issues/41515>).

## Remarks

The source's claims beyond the statement above.

- Abstract (arXiv v1): "an extremely small value of the death rate for facultative social parasites, primarily due to hunting/searching for potential host species, can drive a host extinct globally under certain conditions, while an extremely large value of the death rate can drive the parasite extinct globally."
- Theorem 3.2 (arXiv v1): "… can have none, one, two or three interior equilibria depending on the values of parameters."
- Abstract (arXiv v1): "The ecological system, in particular, can exhibit bi-stability between the facultative-parasite-only equilibrium and the interior coexistence equilibrium when it has two interior equilibria." The source supports the bi-stability by numerical simulations (Figures 1–2), not by a theorem.

## Expansion

Local stability at the boundary follows from the Jacobian's triangular structure there: at $(K_1,0)$ the parasite's invasion rate is $\frac{eaK_1}{1+ahK_1}-d+r_2$, and at $(0,K_2(1-d/r_2))$ the host's invasion rate is $r_1-aK_2(1-d/r_2)$. Persistence follows from these invasion rates together with the simple boundary dynamics (logistic growth on each axis). Interior equilibria are roots of a cubic obtained by eliminating $x_2$ from the host nullcline $x_2=\frac{r_1}{a}(1-x_1/K_1)(1+ahx_1)$; the listed conditions rule out positive roots, so no interior equilibrium exists and the trajectories, bounded in $[0,K_1]\times[0,K_2(r_2+e/h)/r_2]$, converge to the only stable boundary equilibrium.

## Sources

- Yun Kang and Jennifer H. Fewell, *Co-evolutionary dynamics of a host-parasite interaction model: obligate versus facultative social parasitism*, arXiv:1505.04348 (2015), Lemma 3.1, Proposition 3.1, Theorems 3.1–3.3. <https://doi.org/10.48550/arXiv.1505.04348>. Published version: "Co‐evolutionary dynamics of a social parasite–host interaction model: obligate versus facultative social parasitism", Natural Resource Modeling 28(4) (2015), 398–455, <https://doi.org/10.1111/nrm.12078>; locators above refer to the arXiv version.
