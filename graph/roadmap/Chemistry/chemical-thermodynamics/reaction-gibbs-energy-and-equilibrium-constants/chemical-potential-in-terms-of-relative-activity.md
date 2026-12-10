# Chemical potential in terms of relative activity

Relative activity is dimensionless. For a charged species its definition uses the inner electric potential of the phase. For a neutral species the electrical term vanishes, so no phase potential is needed.

Let $\tilde\mu$ be the molar electrochemical potential and $\mu^\circ$ the chemical potential in the chosen standard state, both in J/mol. Let $z$ be the integer charge number, $\phi$ the inner potential in V, $F$ the Faraday constant in C/mol, $T$ the absolute temperature in K and $R$ the molar gas constant in J/(mol·K). The relative activity is

$$
a=\exp\!\left(\frac{\tilde\mu-\mu^\circ-zF\phi}{RT}\right).
$$

Both $zF\phi$ and $RT$ have units J/mol. In the physical interpretation $R,T,F>0$. As a total function of real numerical inputs the definition takes division by zero to give zero: if $RT=0$, the exponent is zero and $a=1$. This convention is not a measurement at absolute zero.

## Remarks

For positive activity $a$, DeVoe’s Eq. (11.8.1) reads $\tilde\mu=\mu^\circ+RT\ln a+zF\phi$ in this page’s notation. When $R,T>0$, solving for $a$ gives the exponential above; the convention at $RT=0$ does not follow from that equation.

## Related results

- [Uniqueness among positive activities](exists-unique-activity.md)
- [Unit activity for a given molar potential](relative-activity-eq-one-iff.md)
- [Change of standard state](relative-activity-change-standard.md)
- [Activity and the molality-basis coefficient](activity-eq-iff-molality-activity-coeffi.md)
- [Potential difference in an ideal-dilute limit](tendsto-potential-sub.md)
- [Potential shift from a multiplicative activity factor](electrochemical-potential-mul-activity.md)

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., [§11.8.1, Eq. (11.8.1)](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant), citing Eq. (10.1.9).
- E. R. Cohen et al., [*Quantities, Units and Symbols in Physical Chemistry*](https://doi.org/10.1039/9781847557889), 3rd ed., RSC Publishing (2007), §2.13, p. 71, note 11: electrochemical potential, including the electrical term for a charged species. The exponential definition solves the physical equation for the activity at $R,T>0$.
