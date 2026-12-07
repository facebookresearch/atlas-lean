# Standard reaction Gibbs energy and the equilibrium constant

At positive absolute temperature the dimensionless equilibrium constant is determined by the standard molar reaction Gibbs energy, using the same standard states for the activities and the Gibbs energies.

Fix $T>0$ (K) and the gas constant $R>0$ (J/(mol·K)). For a finite set of species $i$, let $\nu_i$ be their signed stoichiometric numbers (products positive), $z_i$ their integer charge numbers, and $a_i>0$ their dimensionless activities. Assume $\sum_i\nu_i z_i=0$ and a common inner electric potential for all participating ions. Write $Q=\prod_i a_i^{\nu_i}$ for the reaction quotient and $\Delta_r G$, $\Delta_r G^\circ$ for the molar reaction Gibbs energy and its standard value, in J/mol. The [activity identity](reaction-gibbs-energy-from-the-reaction-quotient.md) then gives

$$
\Delta_r G=0\quad\Longleftrightarrow\quad Q=\exp\!\left(-\frac{\Delta_r G^\circ}{RT}\right).
$$

Consider a closed system containing at least one mixture phase, at fixed temperature and pressure with expansion work only. Suppose the equilibrium can be approached by both positive and negative changes of the reaction extent $\xi$ (mol). The Gibbs energy $G$ (J) has a smooth minimum there, so $(\partial G/\partial\xi)_{T,p}=\Delta_rG=0$ and the affinity $-\Delta_rG$ vanishes. Thus the equilibrium value $K$ of $Q$ satisfies

$$
K=\exp\!\left(-\frac{\Delta_r G^\circ}{RT}\right),\qquad \Delta_r G^\circ=-RT\ln K.
$$

With fixed standard states $K$ depends only on $T$; $Q$ need not. Since $RT>0$, $K>1$, $K=1$, and $K<1$ correspond respectively to negative, zero, and positive $\Delta_r G^\circ$.

## Constraint on the minimization

At fixed temperature and volume the potential minimized at equilibrium is the Helmholtz energy. DeVoe’s Fig. 11.17 gives a case where the Gibbs energy is not minimal there. A stationary observed quantity, without the thermodynamic equilibrium hypotheses, is not evidence for the displayed value of the reaction quotient.

## Depends on

- [Reaction quotient and thermodynamic equilibrium constant](reaction-quotient-and-equilibrium-constant.md)
- [Molar reaction Gibbs energy and its standard value](molar-reaction-gibbs-energy.md)

## Proof depends on

- [Reaction Gibbs energy from the reaction quotient](reaction-gibbs-energy-from-the-reaction-quotient.md): set the reaction Gibbs energy equal to zero and exponentiate.

## Expansion

The scope of the two-sided argument follows from elementary calculus. At a differentiable local minimum in the interior, the left and right difference quotients of $G$ have opposite weak signs, so their common limit is zero. A one-sided boundary provides only one of these inequalities. The converse does not follow: the smooth function $u\mapsto -u^2$ has zero derivative at $u=0$ but a maximum there. These calculus facts do not by themselves establish thermodynamic equilibrium.

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 11.8.1, Eqs. 11.8.8, 11.8.10 and 11.8.11 and the following discussion. [Section 11.8.1](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant)
- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 11.7, Eq. 11.7.4 (reaction equilibrium: $\Delta_rG=0$, with the preceding paragraph on a closed system containing a mixture phase), the affinity of reaction, and the discussion of Fig. 11.17 (constant $T$ and $V$). [Section 11.7](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.07%3A_Gibbs_Energy_and_Reaction_Equilibrium)
- E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd edition, RSC Publishing, 2007, Section 2.11, p. 58 (standard equilibrium constant $K^\circ=\exp(-\Delta_rG^\circ/RT)$, affinity $A=-(\partial G/\partial\xi)_{p,T}$) and p. 61 ($\Delta_rG^\circ=-RT\ln K^\circ$). [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889); [IUPAC PDF](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf)
