# Transformed Gibbs energy of ATP hydrolysis at stated concentrations

For ATP hydrolysis, the general relation between the transformed reaction Gibbs energy at actual concentrations and its standard value reads $\Delta_rG'=\Delta_rG'^\circ+RT\ln([\mathrm{ADP}][\mathrm P_{\mathrm i}]/([\mathrm{ATP}]\,c^\circ))$. A tabulated standard value is therefore not the energy of hydrolysis in a cell.

**Setting.** Fix $T>0$, $P$, $I$, pH and pMg, and consider the biochemical reaction $\mathrm{ATP}+\mathrm{H_2O}=\mathrm{ADP}+\text{phosphate}$, each reactant the equilibrium mixture of its species, as on the page on the [apparent equilibrium constant](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md). Let $[\mathrm{ATP}],[\mathrm{ADP}],[\mathrm P_{\mathrm i}]>0$ be concentrations, $c^\circ=1\ \mathrm{mol\,L^{-1}}$, water the solvent in the pure-solvent convention, and $\Delta_rG'^\circ$ the standard transformed reaction Gibbs energy at these $T$, $I$, pH and pMg.

**Statement.** Property 1 of the [apparent equilibrium constant](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md) page, applied to this reaction, gives

$$
\Delta_rG'=\Delta_rG'^\circ+RT\ln Q',\qquad Q'=\frac{([\mathrm{ADP}]/c^\circ)\,([\mathrm P_{\mathrm i}]/c^\circ)}{[\mathrm{ATP}]/c^\circ}.
$$

$Q'$ is a pure number: each concentration is divided by $c^\circ$, so concentrations given in millimolar are converted before the logarithm is taken, and water contributes no factor.

*Worked example with hypothetical inputs.* Suppose that at the chosen conditions $T=298.15\ \mathrm K$ and $\Delta_rG'^\circ=-30.5\ \mathrm{kJ\,mol^{-1}}$, and that $[\mathrm{ATP}]=[\mathrm{ADP}]=[\mathrm P_{\mathrm i}]=1\ \mathrm{mM}$. Then $Q'=10^{-3}$, $RT\ln Q'=-17.12\ \mathrm{kJ\,mol^{-1}}$ and $\Delta_rG'\approx-47.6\ \mathrm{kJ\,mol^{-1}}$. The inputs are illustrations, not data for a cell, and the standard value belongs to the $T$, $I$, pH and pMg at which it is stated.

The sources quote $-30.5\ \mathrm{kJ\,mol^{-1}}$ as the value under standard conditions and an estimate of about $-57\ \mathrm{kJ\,mol^{-1}}$ for ATP hydrolysis in a living cell. The difference is a statement about concentrations and conditions, not about ATP.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)

## Expansion

The statement is property 1 of the apparent-constant page for the vector with $-1$ on ATP and water and $+1$ on ADP and phosphate; water carries no factor in $Q'$. The example evaluates it with $R=8.314462618\ \mathrm{J\,mol^{-1}\,K^{-1}}$: $RT\ln10^{-3}=-17.12\ \mathrm{kJ\,mol^{-1}}$ at $298.15\ \mathrm K$. That standard values depend on $T$, $I$, pH and pMg is property 5 of the same page.

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, Rice University (2018), Section 6.4 "ATP: Adenosine Triphosphate", <https://openstax.org/books/biology-2e/pages/6-4-atp-adenosine-triphosphate>: $\Delta G=-30.5\ \mathrm{kJ\,mol^{-1}}$ ($-7.3\ \mathrm{kcal\,mol^{-1}}$) for the hydrolysis of ATP into ADP and $\mathrm P_{\mathrm i}$ under standard conditions, and about $-57\ \mathrm{kJ\,mol^{-1}}$ ($-14\ \mathrm{kcal\,mol^{-1}}$) in a living cell.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 5.1 "Basics of Energy", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/05%3A_Energy/5.01%3A_Basics_of_Energy>: $\Delta G=\Delta G^{\circ\prime}+RT\ln(\text{products}/\text{reactants})$; the standard value at pH 7 with other species at $1\ \mathrm M$; that $\Delta G^{\circ\prime}$ decides the direction only at standard conditions; $\Delta G^{\circ\prime}=-30.5\ \mathrm{kJ\,mol^{-1}}$ for hydrolysis to ADP.
