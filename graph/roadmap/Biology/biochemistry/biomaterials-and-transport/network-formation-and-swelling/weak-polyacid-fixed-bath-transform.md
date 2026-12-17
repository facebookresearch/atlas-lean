# Fixed-bath Legendre rewrite of gel equilibrium

Use the weak-polyacid gel energy $W$ on a nonempty bounded open dry reference region $\Omega\subset\mathbb R^3$ with smooth boundary. Let the placement $x:\overline\Omega\to\mathbb R^3$ and the independent mobile-ion concentration fields $C_H,C_+,C_-$ be smooth on $\overline\Omega$, meaning they extend smoothly to a neighborhood of $\overline\Omega$. With $F$ the gradient of $x$ in the dry coordinates, assume $\det F>1$ and $C_H,C_+,C_-,C_A,C_{AH}>0$ throughout $\overline\Omega$. Let $dV$ and $dA$ denote dry volume and boundary area measure, respectively. Let the applied force densities $B:\Omega\to\mathbb R^3$ and $t:\partial\Omega\to\mathbb R^3$ be integrable with respect to $dV$ and $dA$, respectively. Let $\bar n_a$ be the number of particles of species $a$ in the bath, with $S$ denoting solvent and $H,+,-$ denoting the three mobile ions. The conjugate bath electrochemical potentials $\mu_a$ are spatially uniform and constant during variations: the reservoir composition is fixed even when particles are exchanged.

Take arbitrary variation fields $\delta x,\delta C_H,\delta C_+,\delta C_-$ smooth on $\overline\Omega$ in the same sense. Perturb each independent field by a real parameter times its variation field, and compute the induced solvent and site concentrations by molecular incompressibility, electroneutrality, and site conservation as in the definition of $W$. By compactness and the strict inequalities on $\overline\Omega$, these perturbations stay in the energy domain for sufficiently small parameter magnitude. Write $\delta W$ and $\delta\widehat W$ for the pointwise derivatives at parameter zero of the two densities along these perturbations. The exchange variations satisfy $\delta\bar n_a=-\int_\Omega\delta C_a\,dV$ for $a\in\{S,+,-\}$ and $\delta\bar n_H=\int_\Omega(\delta C_A-\delta C_H)\,dV$, where the induced concentration variations are also pointwise derivatives at parameter zero. Define the transformed density by

$$
\widehat W=W-(\mu_+-\mu_H)C_+-(\mu_-+\mu_H)C_- -\mu_S C_S.
$$

For all such variations, the coupled stationarity condition

$$
\int_\Omega\delta W\,dV+\sum_{a\in\{S,H,+,-\}}\mu_a\,\delta\bar n_a=\int_\Omega B\cdot\delta x\,dV+\int_{\partial\Omega} t\cdot\delta x\,dA
$$

is equivalent to

$$
\int_\Omega\delta\widehat W\,dV=\int_\Omega B\cdot\delta x\,dV+\int_{\partial\Omega} t\cdot\delta x\,dA.
$$

## Depends on

- [Nominal Helmholtz free energy of a weak-polyacid gel](weak-polyacid-gel-free-energy.md)

## Proof depends on

None.

## Sources

- R. Marcombe, S. Cai, W. Hong, X. Zhao, Y. Lapusta and Z. Suo, "A theory of constrained swelling of a pH-sensitive hydrogel", Soft Matter 6, 784–793 (2010), doi:10.1039/b917211d, Section 2, Eqs. (2.8)–(2.18), and Section 5, Eqs. (5.1)–(5.3), pp. 790–791.
