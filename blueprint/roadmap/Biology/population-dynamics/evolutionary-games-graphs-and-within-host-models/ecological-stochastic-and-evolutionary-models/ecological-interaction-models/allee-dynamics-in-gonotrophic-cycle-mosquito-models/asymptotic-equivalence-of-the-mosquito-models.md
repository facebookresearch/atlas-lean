# Asymptotic equivalence of the mosquito models

This page compares the full eight-variable mating and blood-meal mosquito model, which has a small parameter for short-lived males, with its seven-variable reduced model over infinite time, for initial data in the basins of the reduced model's equilibria.

**Model.** Aquatic biomass $A$ feeds newly emerged males $M_B$ and females $F_B$; mated females $B$ leave to quest for blood on humans ($Q_H$) or other vertebrates ($Q_V$), become fed ($R_H,R_V$) and return to oviposit:

$$\begin{aligned}
A'&=\lambda_0(a_HR_H+a_VR_V)\Big(1-\frac{A}{L_P}\Big)-(\gamma+\mu_{A1}+\mu_{A2}A)A,\\
\varepsilon M_B'&=(1-\varepsilon\theta)\xi\gamma A-\mu_{M_B}M_B,\qquad
F_B'=\theta\xi\gamma A-SM_BF_B-\mu_{F_B}F_B,\\
B'&=SM_BF_B+a_HR_H+a_VR_V-(b+\mu_B)B,\\
Q_H'&=b\omega B-(\tau_HH+\mu_{Q_H})Q_H,\qquad Q_V'=b(1-\omega)B-(\tau_VV+\mu_{Q_V})Q_V,\\
R_H'&=p\tau_HHQ_H-(a_H+\mu_{R_H})R_H,\qquad R_V'=q\tau_VVQ_V-(a_V+\mu_{R_V})R_V .
\end{aligned}$$

The small parameter $\varepsilon$ encodes short-lived, abundantly recruited males (large male death rate and biomass-to-individual conversion, small female fraction). Here $\lambda_0$ is the per capita oviposition rate, $a_H,a_V$ the return rates of fed females, $L_P$ the carrying capacity of the pond, $\gamma$ the rate at which aquatic forms become terrestrial, $\mu_{A1}$ and $\mu_{A2}A$ the natural and overcrowding death rates of aquatic forms, $\xi$ the biomass-to-individual conversion factor, $\theta$ the female fraction, $S$ the male–female mating contact rate, $b$ the rate of leaving to quest, $\omega$ the human blood preference, $\tau_H,\tau_V$ the contact rates with the constant human and vertebrate densities $H,V$, $p,q$ the probabilities of a successful blood meal, and each $\mu_y$ the death rate of stage $y$. Setting $\varepsilon=0$ gives the quasi-steady state $M_B=\xi\gamma A/\mu_{M_B}$ and a 7-dimensional reduced system in which mating enters as $\alpha AF_B$ with $\alpha=S\xi\gamma/\mu_{M_B}$: for $\mathbf{x}=(A,F_B,B,Q_H,Q_V,R_H,R_V)$,

$$\begin{aligned}
A'&=\lambda_0(a_HR_H+a_VR_V)\Big(1-\frac{A}{L_P}\Big)-(\gamma+\mu_{A1}+\mu_{A2}A)A,\\
F_B'&=\theta\xi\gamma A-\alpha AF_B-\mu_{F_B}F_B,\qquad
B'=\alpha AF_B+a_HR_H+a_VR_V-(b+\mu_B)B,
\end{aligned}$$

with the same equations for $Q_H,Q_V,R_H,R_V$ as in the full system. The reduced system is studied on its invariant set $\Omega=\{0\le A\le L_P,\ 0\le F_B\le\theta\mu_{M_B}/S\}$ of nonnegative $\mathbf{x}$. Vectors are ordered componentwise: $\mathbf{a}\le\mathbf{b}$ if $a_i\le b_i$ for every component $i$, $\mathbf{a}<\mathbf{b}$ if $\mathbf{a}\le\mathbf{b}$ and $\mathbf{a}\ne\mathbf{b}$, and $[\mathbf{a},\mathbf{b}]=\{\mathbf{x}:\mathbf{a}\le\mathbf{x}\le\mathbf{b}\}$.

**Thresholds.** Let

$$\mathcal{R}=\frac{b}{b+\mu_B}\Big(\frac{(1-\omega)qa_V}{a_V+\mu_{R_V}}\frac{\tau_VV}{\tau_VV+\mu_{Q_V}}+\frac{\omega pa_H}{a_H+\mu_{R_H}}\frac{\tau_HH}{\tau_HH+\mu_{Q_H}}\Big)<1$$

(the mean number of returning reproductive cycles per breeding female), $\rho\mathcal{D}=\frac{\lambda_0\theta\xi\gamma}{\mu_{A2}}\frac{\mathcal{R}}{1-\mathcal{R}}$, $\Gamma=\frac{\gamma+\mu_{A1}}{\mu_{A2}}$, $\Delta=\frac{\mu_{F_B}}{\alpha}$, $l=1/L_P$, and

$$N^*=\Gamma+\Delta+2l\Gamma\Delta+2\sqrt{\Gamma\Delta+l(\Gamma+\Delta)\Gamma\Delta+l^2\Gamma^2\Delta^2}\qquad\big(=(\sqrt\Gamma+\sqrt\Delta)^2\text{ if }l=0\big).$$

Nonzero equilibria have aquatic level $A$ solving $(l\rho\mathcal{D}+1)A^2+(\Gamma+\Delta-\rho\mathcal{D})A+\Gamma\Delta=0$, $0<A<L_P$. When $\rho\mathcal{D}>N^*$, $A_1$ denotes the smaller root of this equation, and when $\rho\mathcal{D}=N^*$, $A_{12}$ denotes its double root. For $0\le A\le L_P$, let $\mathbf{x}^*(A)=(A,F_B^*,B^*,Q_H^*,Q_V^*,R_H^*,R_V^*)$ with $f=\theta\xi\gamma\alpha A^2/(\mu_{F_B}+\alpha A)$ and

$$F_B^*=\frac{\theta\xi\gamma A}{\mu_{F_B}+\alpha A},\quad B^*=\frac{f}{(b+\mu_B)(1-\mathcal{R})},\quad Q_H^*=\frac{b\omega B^*}{\tau_HH+\mu_{Q_H}},\quad Q_V^*=\frac{b(1-\omega)B^*}{\tau_VV+\mu_{Q_V}},\quad R_H^*=\frac{p\tau_HHQ_H^*}{a_H+\mu_{R_H}},\quad R_V^*=\frac{q\tau_VVQ_V^*}{a_V+\mu_{R_V}}.$$

**Basins and solutions.** The basins of the reduced system's equilibria are $\Omega$ if $\rho\mathcal{D}<N^*$, and $([\mathbf{0},\mathbf{x}^*(A^*)]\setminus\{\mathbf{x}^*(A^*)\})\cup\{\mathbf{x}\in\Omega:\mathbf{x}>\mathbf{x}^*(A^*)\}$ if $\rho\mathcal{D}\ge N^*$, where $A^*=A_1$ if $\rho\mathcal{D}>N^*$ and $A^*=A_{12}$ if $\rho\mathcal{D}=N^*$. For initial values $A(0),M_B(0),F_B(0),\dots,R_V(0)$, let $\mathbf{x}_\varepsilon(t)=(A_\varepsilon,F_{B,\varepsilon},B_\varepsilon,Q_{H,\varepsilon},Q_{V,\varepsilon},R_{H,\varepsilon},R_{V,\varepsilon})(t)$ be the seven slow components and $M_{B,\varepsilon}(t)$ the male component of the solution of the full system, and let $\mathbf{x}_0(t)$, with first component $A_0(t)$, be the solution of the reduced system with the same seven initial values. $O(\varepsilon)$ denotes a term bounded by a constant times $\varepsilon$ as $\varepsilon\to0$.

**Theorem.** For initial data $(A,F_B,B,Q_H,Q_V,R_H,R_V)(0)$ in these basins and arbitrary $M_B(0)\ge0$, solutions of the full system satisfy $\mathbf{x}_\varepsilon(t)=\mathbf{x}_0(t)+O(\varepsilon)$ uniformly on $[0,\infty)$ for the seven slow variables, and $M_{B,\varepsilon}(t)=\xi\gamma A_0(t)/\mu_{M_B}+O(\varepsilon)$ uniformly on $[t_0,\infty)$ for every $t_0>0$.

## Expansion

The Tikhonov singular-perturbation theorem, upgraded to infinite time intervals for initial data in basins of hyperbolic equilibria, transfers the picture to the full model.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Theorem 4.1.
