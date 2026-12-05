# Chemical potential in terms of relative activity

The relative activity is dimensionless. It is inferred from a molar potential only after the temperature, the standard state and the electric potential of the phase have been specified.

For molar electrochemical potential $\tilde\mu$ and standard chemical potential $\mu^\circ$ (both in J/mol), integer charge number $z$, phase inner potential $\phi$ (V), and Faraday constant $F$ (C/mol), define

$$
a=\exp\!\left(\frac{\tilde\mu-\mu^\circ-zF\phi}{RT}\right).
$$

Here $R$ is the molar gas constant in J/(mol·K) and $T$ is absolute temperature in K. Both $zF\phi$ and $RT$ have units J/mol, so the exponent is a pure number. Physically $R,T,F>0$. For arbitrary real numerical inputs the displayed function uses total division: a zero denominator gives exponent zero and hence $a=1$. That value is a mathematical convention, not an activity measurement at absolute zero.

## Interpreting the activity

At positive $R,T$, this is the [unique positive activity](exists-unique-activity.md) satisfying $\tilde\mu=\mu^\circ+RT\ln a+zF\phi$. The electrical term is absent when $z=0$. The [unit-activity criterion](relative-activity-eq-one-iff.md) and the [effect of changing the standard state](relative-activity-change-standard.md) distinguish a reference choice from a change in sample composition.

For a solute at the standard pressure $p^\circ$ on the molality basis, let $m>0$ be its [molality](../../solutions-and-aqueous-equilibria/concentration-units-of-solutions/molality.md) and $m^\circ=1\,\mathrm{mol\,kg^{-1}}$. The [activity coefficient](activity-eq-iff-molality-activity-coeffi.md) is the dimensionless ratio $\gamma=a/(m/m^\circ)$. The ideal-dilute limit is $\gamma\to1$ as the solute molalities tend to zero, not an identity at finite molality. Neglecting a [pressure correction](electrochemical-potential-mul-activity.md) away from $p^\circ$ is a separate approximation. On a concentration standard, the corresponding ideal expression uses $c/c^\circ$, not the dimensional concentration $c$ alone; $c$ and its positive reference $c^\circ$ use the same concentration unit.

## Sources


- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 11.8.1, Eq. 11.8.1 (citing Eq. 10.1.9) and Sec. 14.4 for $a_+=\gamma_+m_+/m^\circ$ with pressure factors set to unity. [Section 11.8.1](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant)
- E. R. Cohen, T. Cvitaš, J. G. Frey, B. Holmström, K. Kuchitsu, R. Marquardt, I. Mills, F. Pavese, M. Quack, J. Stohner, H. L. Strauss, M. Takami and A. J. Thor, *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd edition, RSC Publishing, 2007, Section 2.13, p. 71 (electrochemical potential $\tilde\mu_B=\mu_B^\circ+RT\ln a_B+z_BF\phi$, note 11). [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889); [IUPAC PDF](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf)
