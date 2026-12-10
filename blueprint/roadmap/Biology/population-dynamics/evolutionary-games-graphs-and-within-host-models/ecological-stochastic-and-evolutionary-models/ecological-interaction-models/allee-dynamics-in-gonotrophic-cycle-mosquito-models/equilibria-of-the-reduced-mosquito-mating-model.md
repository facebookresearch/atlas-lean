# Equilibria of the reduced mosquito mating model

This page concerns the steady states of the reduced (quasi-steady-state) mating and blood-meal mosquito model: how many equilibria it has on its invariant set, depending on a threshold parameter, and how the positive ones move as that parameter grows.

**Model.** The reduced model is the 7-dimensional system obtained from the mating and blood-meal mosquito model by the quasi-steady state $M_B=\xi\gamma A/\mu_{M_B}$ for the short-lived newly emerged males. Its state is $\mathbf{x}=(A,F_B,B,Q_H,Q_V,R_H,R_V)$: aquatic biomass $A$, newly emerged females $F_B$, mated (breeding) females $B$, females questing for blood on humans ($Q_H$) or other vertebrates ($Q_V$), and fed females ($R_H,R_V$) that return to oviposit:

$$\begin{aligned}
A'&=\lambda_0(a_HR_H+a_VR_V)\Big(1-\frac{A}{L_P}\Big)-(\gamma+\mu_{A1}+\mu_{A2}A)A,\\
F_B'&=\theta\xi\gamma A-\alpha AF_B-\mu_{F_B}F_B,\qquad
B'=\alpha AF_B+a_HR_H+a_VR_V-(b+\mu_B)B,\\
Q_H'&=b\omega B-(\tau_HH+\mu_{Q_H})Q_H,\qquad Q_V'=b(1-\omega)B-(\tau_VV+\mu_{Q_V})Q_V,\\
R_H'&=p\tau_HHQ_H-(a_H+\mu_{R_H})R_H,\qquad R_V'=q\tau_VVQ_V-(a_V+\mu_{R_V})R_V,
\end{aligned}$$

where mating enters as $\alpha AF_B$ with $\alpha=S\xi\gamma/\mu_{M_B}$. Here $\lambda_0$ is the per capita oviposition rate, $a_H,a_V$ the return rates of fed females, $L_P$ the carrying capacity of the pond, $\gamma$ the rate at which aquatic forms become terrestrial, $\mu_{A1}$ and $\mu_{A2}A$ the natural and overcrowding death rates of aquatic forms, $\xi$ the biomass-to-individual conversion factor, $\theta$ the female fraction, $S$ the male–female mating contact rate, $b$ the rate of leaving to quest, $\omega$ the human blood preference, $\tau_H,\tau_V$ the contact rates with the constant human and vertebrate densities $H,V$, $p,q$ the probabilities of a successful blood meal, and each $\mu_y$ the death rate of stage $y$. The system is studied on the invariant set $\Omega=\{0\le A\le L_P,\ 0\le F_B\le\theta\mu_{M_B}/S\}$ of nonnegative $\mathbf{x}$, and $\mathbf{0}$ is the extinction state. Vectors are ordered componentwise: $\mathbf{a}\ll\mathbf{b}$ means $a_i<b_i$ for every component $i$.

**Thresholds.** Let

$$\mathcal{R}=\frac{b}{b+\mu_B}\Big(\frac{(1-\omega)qa_V}{a_V+\mu_{R_V}}\frac{\tau_VV}{\tau_VV+\mu_{Q_V}}+\frac{\omega pa_H}{a_H+\mu_{R_H}}\frac{\tau_HH}{\tau_HH+\mu_{Q_H}}\Big)<1$$

(the mean number of returning reproductive cycles per breeding female), $\rho\mathcal{D}=\frac{\lambda_0\theta\xi\gamma}{\mu_{A2}}\frac{\mathcal{R}}{1-\mathcal{R}}$, $\Gamma=\frac{\gamma+\mu_{A1}}{\mu_{A2}}$, $\Delta=\frac{\mu_{F_B}}{\alpha}$, $l=1/L_P$, and

$$N^*=\Gamma+\Delta+2l\Gamma\Delta+2\sqrt{\Gamma\Delta+l(\Gamma+\Delta)\Gamma\Delta+l^2\Gamma^2\Delta^2}\qquad\big(=(\sqrt\Gamma+\sqrt\Delta)^2\text{ if }l=0\big).$$

Nonzero equilibria have aquatic level $A$ solving $(l\rho\mathcal{D}+1)A^2+(\Gamma+\Delta-\rho\mathcal{D})A+\Gamma\Delta=0$, $0<A<L_P$. When $\rho\mathcal{D}>N^*$, $A_1$ and $A_2$ denote the smaller and the larger root of this equation, and when $\rho\mathcal{D}=N^*$, $A_{12}$ denotes its double root. For $0\le A\le L_P$, let $\mathbf{x}^*(A)=(A,F_B^*,B^*,Q_H^*,Q_V^*,R_H^*,R_V^*)$ be the point at which all equations but the first vanish: with $f=\theta\xi\gamma\alpha A^2/(\mu_{F_B}+\alpha A)$,

$$F_B^*=\frac{\theta\xi\gamma A}{\mu_{F_B}+\alpha A},\quad B^*=\frac{f}{(b+\mu_B)(1-\mathcal{R})},\quad Q_H^*=\frac{b\omega B^*}{\tau_HH+\mu_{Q_H}},\quad Q_V^*=\frac{b(1-\omega)B^*}{\tau_VV+\mu_{Q_V}},\quad R_H^*=\frac{p\tau_HHQ_H^*}{a_H+\mu_{R_H}},\quad R_V^*=\frac{q\tau_VVQ_V^*}{a_V+\mu_{R_V}}.$$

**Theorem.** For the reduced system on $\Omega$: (i) if $\rho\mathcal{D}<N^*$, the extinction state $\mathbf{0}$ is the only equilibrium; (ii) if $\rho\mathcal{D}=N^*$, there is one positive equilibrium $\mathbf{x}^*(A_{12})$; (iii) if $\rho\mathcal{D}>N^*$, there are two ordered positive equilibria $\mathbf{0}\ll\mathbf{x}^*(A_1)\ll\mathbf{x}^*(A_2)$. As $\rho\mathcal{D}$ increases from $N^*$ to $\infty$, $A_1$ decreases to $0$ and $A_2$ increases to $L_P$.

## Expansion

Solving the linear stages ($B,Q,R$) via the nonsingular Metzler matrix of the gonotrophic cycle gives $a_HR_H+a_VR_V=f\mathcal{R}/(1-\mathcal{R})$ with $f=\theta\xi\gamma\alpha A^2/(\mu_{F_B}+\alpha A)$, which reduces equilibria to one cubic in $A$; $N^*$ is the value at which its quadratic factor has a double root (a saddle–node).

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Theorem 3.2 (Existence of Steady State Solutions).
