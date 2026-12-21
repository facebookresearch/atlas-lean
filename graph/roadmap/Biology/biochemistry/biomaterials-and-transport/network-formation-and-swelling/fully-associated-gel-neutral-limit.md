# Neutral free-swelling balance at full acid association

In the isotropic free-swelling model take the stretch $\lambda>1$ and the swollen-to-dry volume ratio $J=\lambda^3$, with $N,v_S,kT>0$ and $\chi\in\mathbb R$ as in the nominal gel energy. Impose the ideal fully associated endpoint $C_A=0$ and $C_{AH}=f/v$ instead of the interior dissociation equation. For $a\in\{H,+,-\}$ let $c_a=C_a/J>0$ and $\bar c_a>0$ be the number concentrations in the swollen gel and bath, respectively. Retain the Donnan partition equations, the neutral charge balances, and the zero-stress mechanical balance:

$$
\begin{aligned}
\frac{c_+}{\bar c_+}&=\frac{c_H}{\bar c_H}, \qquad
\frac{c_-}{\bar c_-}=\frac{\bar c_H}{c_H},\\
c_H+c_+&=c_-, \qquad \bar c_H+\bar c_+=\bar c_-,\\
\frac{N}{J}(\lambda^2-1)+\frac{1}{v_S}\bigl[\log(1-J^{-1})+J^{-1}+\chi J^{-2}\bigr]
&=c_H+c_++c_- -\bar c_H-\bar c_+-\bar c_-.
\end{aligned}
$$

Then $c_H=\bar c_H$, $c_+=\bar c_+$, and $c_-=\bar c_-$. Thus the mobile-ion osmotic pressure difference $kT(c_H+c_++c_- -\bar c_H-\bar c_+-\bar c_-)$ is zero, and the mechanical balance reduces to the neutral free-swelling equation in this model's normalization:

$$
Nv_S(\lambda^{-1}-\lambda^{-3})+\log(1-\lambda^{-3})+\lambda^{-3}+\chi\lambda^{-6}=0.
$$

## Depends on

- [Nominal Helmholtz free energy of a weak-polyacid gel](weak-polyacid-gel-free-energy.md)
- [Equations for isotropic free swelling of a weak-polyacid gel](weak-polyacid-free-swelling-equations.md)
- [Free-swelling equilibrium of a neutral gel (Flory–Rehner)](free-swelling-equilibrium-of-a-neutral-gel.md)

## Proof depends on

None.

## Sources

- R. Marcombe, S. Cai, W. Hong, X. Zhao, Y. Lapusta and Z. Suo, "A theory of constrained swelling of a pH-sensitive hydrogel", Soft Matter 6, 784–793 (2010), doi:10.1039/b917211d, Section 2, Eqs. (2.13)–(2.15); Section 3, Eqs. (3.10)–(3.14); and Section 4, the isotropic free-gel case and the fully associated limit, Eqs. (4.1)–(4.2), pp. 788–789.
