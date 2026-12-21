# Equations for isotropic free swelling of a weak-polyacid gel

Consider a homogeneous equilibrium of the weak-polyacid gel under the fixed-bath stationarity condition, with no applied body force or traction and no prescribed displacement. Suppose $F=\lambda I_3$ with $\lambda>1$, where $I_3$ is the three-dimensional identity, so the ratio of swollen volume to dry volume is $J=\lambda^3$. Use the parameters and species of the nominal gel energy. Assume $kT>0$, both site concentrations are positive, and the molar dissociation constant $K_a>0$ satisfies $N_AK_a=c_H^{\mathrm{ref}}\exp(-\gamma/(kT))$, with $N_A$ the Avogadro constant. For each mobile species $a\in\{H,+,-\}$, write $c_a=C_a/J$ for its number concentration in the swollen gel and $\bar c_a$ for its number concentration in the bath. All mobile concentrations are positive. For bath inputs $\mathrm{pH}\in\mathbb R$ and molar counterion concentration $s>0$, set $\bar c_H=N_A(10^{-\mathrm{pH}}\,\mathrm{mol}\,\mathrm L^{-1})$, $\bar c_+=N_A s$, and $\bar c_-=\bar c_H+\bar c_+$ by bath electroneutrality. Use compatible volume units throughout. Let $q=c_H+c_+-c_-$ be the fixed negative-site concentration per unit swollen volume, so $0<q<f/(vJ)$.

Assume the dilute-bath electrochemical potentials satisfy

$$
\begin{aligned}
\mu_+-\mu_H&=kT\log\!\left(\frac{\bar c_+c_H^{\mathrm{ref}}}{c_+^{\mathrm{ref}}\bar c_H}\right),\\
\mu_-+\mu_H&=kT\log\!\left(\frac{\bar c_-\bar c_H}{c_-^{\mathrm{ref}}c_H^{\mathrm{ref}}}\right),\\
\mu_S&=-kT v_S(\bar c_H+\bar c_++\bar c_-),
\end{aligned}
$$

where $\mu_S$ is relative to pure solvent and the $c_a^{\mathrm{ref}}$ are exactly the reference concentrations in $W_{\mathrm{ion}}$.

Then the stretch and the three mobile concentrations satisfy

$$
\begin{aligned}
\frac{c_+}{\bar c_+}&=\frac{c_H}{\bar c_H}, \qquad
\frac{c_-}{\bar c_-}=\frac{\bar c_H}{c_H},\\
\frac{c_H q}{f/(vJ)-q}&=N_A K_a,\\
\frac{N}{J}(\lambda^2-1)+\frac{1}{v_S}\bigl[\log(1-J^{-1})+J^{-1}+\chi J^{-2}\bigr]
&=c_H+c_++c_- -\bar c_H-\bar c_+-\bar c_-.
\end{aligned}
$$

The first line gives the two Donnan partition equations. The last line is the zero-stress mechanical balance divided by $kT$.

## Depends on

- [Nominal Helmholtz free energy of a weak-polyacid gel](weak-polyacid-gel-free-energy.md)
- [Fixed-bath Legendre rewrite of gel equilibrium](weak-polyacid-fixed-bath-transform.md)

## Proof depends on

None.

## Sources

- R. Marcombe, S. Cai, W. Hong, X. Zhao, Y. Lapusta and Z. Suo, "A theory of constrained swelling of a pH-sensitive hydrogel", Soft Matter 6, 784–793 (2010), doi:10.1039/b917211d, Section 2, Eqs. (2.19)–(2.24); Section 3, Eqs. (3.1)–(3.3), p. 787, and Eqs. (3.9)–(3.16) and the bath-composition paragraph, p. 788; Section 4, the stress-free isotropic case in Figs. 3(a) and 4, pp. 788–789.
