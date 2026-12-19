# Invariance of seawater total alkalinity under CO2 exchange versus calcification

By electroneutrality, total alkalinity equals the net charge of the conservative ions of seawater; hence adding or removing neutral $\mathrm{CO_2}$ changes DIC but leaves total alkalinity unchanged, while dissolving or precipitating $\mathrm{CaCO_3}$ changes alkalinity and DIC in the exact ratio $2:1$.

Model seawater as an electroneutral solution whose charged species are the conservative ions $\mathrm{Na^+}$, $\mathrm{K^+}$, $\mathrm{Mg^{2+}}$, $\mathrm{Ca^{2+}}$, $\mathrm{Cl^-}$ and $\mathrm{SO_4^{2-}}$ (treated as fully dissociated, so sulfate and fluoride protonation, nutrients and organic acids are neglected) together with $\mathrm{H^+}$, $\mathrm{OH^-}$, $\mathrm{HCO_3^-}$, $\mathrm{CO_3^{2-}}$ and $\mathrm{B(OH)_4^-}$. All concentrations are in $\mathrm{mol\,kg^{-1}}$ of seawater. The total alkalinity and the dissolved inorganic carbon are

$$
\mathrm{TA}=[\mathrm{HCO_3^-}]+2[\mathrm{CO_3^{2-}}]+[\mathrm{B(OH)_4^-}]+[\mathrm{OH^-}]-[\mathrm{H^+}],\qquad \mathrm{DIC}=[\mathrm{CO_2^{\ast}}]+[\mathrm{HCO_3^-}]+[\mathrm{CO_3^{2-}}].
$$

Define the conservative charge

$$
Q=[\mathrm{Na^+}]+[\mathrm{K^+}]+2[\mathrm{Mg^{2+}}]+2[\mathrm{Ca^{2+}}]-[\mathrm{Cl^-}]-2[\mathrm{SO_4^{2-}}].
$$

**Theorem.** (a) Electroneutrality implies $\mathrm{TA}=Q$ in every state, whatever the temperature, pressure and pH. (b) Let a parcel be otherwise closed and open only to the stated gas exchange, and let $n\in\mathbb{R}$ mol of $\mathrm{CO_2}$ per kg of seawater enter ($n>0$) or leave ($n<0$) it, with $\mathrm{DIC}+n\ge0$; then, in any electroneutral final state, $\Delta\mathrm{DIC}=n$ and $\Delta\mathrm{TA}=0$. (c) If instead $n$ mol of $\mathrm{CaCO_3}$ per kg dissolves ($n>0$) or precipitates ($n<0$), with $\mathrm{DIC}+n\ge0$ and $[\mathrm{Ca^{2+}}]+n\ge0$, then $\Delta\mathrm{DIC}=n$ and $\Delta\mathrm{TA}=2n$, so $\Delta\mathrm{TA}=2\,\Delta\mathrm{DIC}$.

The mass of seawater in the parcel is held fixed (the mass added or removed is negligible), total boron is unchanged by both processes, and the conservative-ion concentrations change only through the $\mathrm{Ca^{2+}}$ term in (c). How the carbonate species redistribute after each process, given by the [Bjerrum fractions](bjerrum-carbonate-speciation-fractions.md), is background: the conclusions need only charge balance and carbon accounting.

## Depends on

- [The three carbonate species sum to the total dissolved carbon](../../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md)

## Proof depends on

None.

## Expansion

Charge balance reads $[\mathrm{Na^+}]+[\mathrm{K^+}]+2[\mathrm{Mg^{2+}}]+2[\mathrm{Ca^{2+}}]+[\mathrm{H^+}]=[\mathrm{Cl^-}]+2[\mathrm{SO_4^{2-}}]+[\mathrm{HCO_3^-}]+2[\mathrm{CO_3^{2-}}]+[\mathrm{B(OH)_4^-}]+[\mathrm{OH^-}]$, and rearranging gives (a). Neutral $\mathrm{CO_2}$ carries no charge and changes none of the conservative ions, so $Q$, and hence TA by (a), is unchanged, while carbon is conserved, so DIC changes by $n$. Dissolving $n$ mol of $\mathrm{CaCO_3}$ adds $n$ to $[\mathrm{Ca^{2+}}]$, raising $Q$ by $2n$, and adds $n$ mol of carbon to DIC; the feasibility conditions keep the final concentrations nonnegative.

## Sources

- D. A. Wolf-Gladrow, R. E. Zeebe, C. Klaas, A. Körtzinger, and A. G. Dickson, Total alkalinity: The explicit conservative expression and its application to biogeochemical processes, Mar. Chem. 106 (2007), 287–300, [DOI:10.1016/j.marchem.2007.01.006](https://doi.org/10.1016/j.marchem.2007.01.006)
