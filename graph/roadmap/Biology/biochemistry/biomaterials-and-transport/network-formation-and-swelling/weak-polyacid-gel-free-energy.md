# Nominal Helmholtz free energy of a weak-polyacid gel

Take the dry, stress-free network as the reference. Let $F\in\mathbb R^{3\times3}$ be its deformation gradient, with $J=\det F>1$. Write $kT>0$ for Boltzmann's constant times the absolute temperature, $N>0$ for the number of polymer chains per unit dry volume, $v>0$ for the volume per monomer, $v_S>0$ for the volume per solvent molecule, $f>0$ for the number of acid sites per monomer, and $\chi\in\mathbb R$ for the dimensionless mixing parameter. All $C$ concentrations count particles or sites per unit dry volume. The mobile-ion labels $H,+,-$ denote hydrogen ions, monovalent counterions, and monovalent co-ions, respectively. Neglect water dissociation and the volume occupied by ions. Given positive mobile-ion concentrations $C_H,C_+,C_-$, impose electroneutrality and conservation of acid sites by setting $C_A=C_H+C_+-C_-$ for the negatively charged sites and $C_{AH}=f/v-C_A$ for the associated sites. Require $0\le C_A\le f/v$. Molecular incompressibility gives the solvent concentration $C_S=(J-1)/v_S$.

The nominal Helmholtz free-energy density is

$$
\begin{aligned}
W(F,C_H,C_+,C_-)&=W_{\mathrm{net}}+W_{\mathrm{sol}}+W_{\mathrm{ion}}+W_{\mathrm{dis}},\\
W_{\mathrm{net}}&=\frac{NkT}{2}\left(\sum_{i=1}^{3}\sum_{K=1}^{3}F_{iK}^{2}-3-2\log J\right),\\
W_{\mathrm{sol}}&=\frac{kT}{v_S}\left[(J-1)\log(1-J^{-1})-\frac{\chi}{J}\right],\\
W_{\mathrm{ion}}&=kT\sum_{a\in\{H,+,-\}} C_a\left[\log\!\left(\frac{C_a}{Jc_a^{\mathrm{ref}}}\right)-1\right],\\
W_{\mathrm{dis}}&=kT\left[C_A\log\!\left(\frac{C_A}{f/v}\right)+C_{AH}\log\!\left(\frac{C_{AH}}{f/v}\right)\right]+\gamma C_A.
\end{aligned}
$$

Here $c_a^{\mathrm{ref}}>0$ is the reference number concentration for species $a$, in the same units as $C_a/J$, $\gamma\in\mathbb R$ is the enthalpy change per dissociated site, and all logarithms are natural. A term with a zero site concentration is interpreted by continuous extension. If dissociation is parametrized by the molar constant $K_a>0$, choose $\gamma$ so that $N_AK_a=c_H^{\mathrm{ref}}\exp(-\gamma/(kT))$, where $N_A$ is the Avogadro constant and the volume units are compatible.

## Depends on

- [Gaussian network stretching free energy](gaussian-network-stretching-free-energy.md)
- [Flory–Huggins mixing free energy of a swollen network](flory-huggins-mixing-free-energy-of-a-swollen-network.md)

## Proof depends on

None.

## Sources

- R. Marcombe, S. Cai, W. Hong, X. Zhao, Y. Lapusta and Z. Suo, "A theory of constrained swelling of a pH-sensitive hydrogel", Soft Matter 6, 784–793 (2010), doi:10.1039/b917211d, Section 2, Eqs. (2.13)–(2.17), and Section 3, Eqs. (3.4)–(3.8) and (3.16).
