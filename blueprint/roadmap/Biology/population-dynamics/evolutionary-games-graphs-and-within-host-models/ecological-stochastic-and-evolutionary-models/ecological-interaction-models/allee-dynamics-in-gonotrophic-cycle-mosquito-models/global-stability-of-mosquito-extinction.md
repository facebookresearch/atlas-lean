# Global stability of mosquito extinction

This page asks what happens to the reduced mating and blood-meal mosquito model when its reproduction parameter lies below the saddle–node threshold: which equilibria exist and where its trajectories go.

**Model.** The reduced model is the 7-dimensional system obtained from the mating and blood-meal mosquito model by the quasi-steady state $M_B=\xi\gamma A/\mu_{M_B}$ for the short-lived newly emerged males. Its state is $\mathbf{x}=(A,F_B,B,Q_H,Q_V,R_H,R_V)$: aquatic biomass $A$, newly emerged females $F_B$, mated (breeding) females $B$, females questing for blood on humans ($Q_H$) or other vertebrates ($Q_V$), and fed females ($R_H,R_V$) that return to oviposit:

$$\begin{aligned}
A'&=\lambda_0(a_HR_H+a_VR_V)\Big(1-\frac{A}{L_P}\Big)-(\gamma+\mu_{A1}+\mu_{A2}A)A,\\
F_B'&=\theta\xi\gamma A-\alpha AF_B-\mu_{F_B}F_B,\qquad
B'=\alpha AF_B+a_HR_H+a_VR_V-(b+\mu_B)B,\\
Q_H'&=b\omega B-(\tau_HH+\mu_{Q_H})Q_H,\qquad Q_V'=b(1-\omega)B-(\tau_VV+\mu_{Q_V})Q_V,\\
R_H'&=p\tau_HHQ_H-(a_H+\mu_{R_H})R_H,\qquad R_V'=q\tau_VVQ_V-(a_V+\mu_{R_V})R_V,
\end{aligned}$$

where mating enters as $\alpha AF_B$ with $\alpha=S\xi\gamma/\mu_{M_B}$. Here $\lambda_0$ is the per capita oviposition rate, $a_H,a_V$ the return rates of fed females, $L_P$ the carrying capacity of the pond, $\gamma$ the rate at which aquatic forms become terrestrial, $\mu_{A1}$ and $\mu_{A2}A$ the natural and overcrowding death rates of aquatic forms, $\xi$ the biomass-to-individual conversion factor, $\theta$ the female fraction, $S$ the male–female mating contact rate, $b$ the rate of leaving to quest, $\omega$ the human blood preference, $\tau_H,\tau_V$ the contact rates with the constant human and vertebrate densities $H,V$, $p,q$ the probabilities of a successful blood meal, and each $\mu_y$ the death rate of stage $y$. The system is studied on the invariant set $\Omega=\{0\le A\le L_P,\ 0\le F_B\le\theta\mu_{M_B}/S\}$ of nonnegative $\mathbf{x}$ (on which it is cooperative), and $\mathbf{0}$ is the extinction state.

**Thresholds.** Let

$$\mathcal{R}=\frac{b}{b+\mu_B}\Big(\frac{(1-\omega)qa_V}{a_V+\mu_{R_V}}\frac{\tau_VV}{\tau_VV+\mu_{Q_V}}+\frac{\omega pa_H}{a_H+\mu_{R_H}}\frac{\tau_HH}{\tau_HH+\mu_{Q_H}}\Big)<1$$

(the mean number of returning reproductive cycles per breeding female), $\rho\mathcal{D}=\frac{\lambda_0\theta\xi\gamma}{\mu_{A2}}\frac{\mathcal{R}}{1-\mathcal{R}}$, $\Gamma=\frac{\gamma+\mu_{A1}}{\mu_{A2}}$, $\Delta=\frac{\mu_{F_B}}{\alpha}$, $l=1/L_P$, and

$$N^*=\Gamma+\Delta+2l\Gamma\Delta+2\sqrt{\Gamma\Delta+l(\Gamma+\Delta)\Gamma\Delta+l^2\Gamma^2\Delta^2}\qquad\big(=(\sqrt\Gamma+\sqrt\Delta)^2\text{ if }l=0\big).$$

**Theorem.** For the reduced system on the invariant set $\Omega$, if $\rho\mathcal{D}<N^*$, the extinction state $\mathbf{0}$ is the only equilibrium and is globally asymptotically stable.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Theorem 3.3 (with Theorem 3.2, item 1, for the uniqueness of the equilibrium).
