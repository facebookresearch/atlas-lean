# Data of the multiphase Cahn–Hilliard–Darcy model

A permeability $K > 0$, free-energy
coefficients $A, B > 0$, a potential $\Psi : \mathbb R^L \to \mathbb R$, a gradient energy
$a(\varphi, \nabla\varphi)$, a chemical free energy $N(\varphi, \sigma)$, mobility tensors
$C(\varphi, \sigma) \in \mathbb R^{L \times L}$ and $D(\varphi, \sigma) \in \mathbb R^{M \times M}$,
and mass exchange terms $U(\varphi, \sigma) \in \mathbb R^L$ and
$S(\varphi, \sigma) \in \mathbb R^M$. The functions $\Psi$, $a$, $N$ and every entry of $C$ and
$D$ are `ContDiff ℝ ∞` on the whole space of their arguments. The source's assumptions on the
wells of $\Psi$ and on the sign and column sums of $C$ and $D$ are not fields of this structure.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Eqs. (2.18), (2.28c) and (2.35).
