# A salinity-based two-endmember tracer residual

Suppose a bottle contains water from two sources, A and B. Use salinity to infer the fraction of each source, then use those fractions to predict a second, dissolved property. The observed tracer is held out of the fraction calculation: it tests the prediction rather than helping to fit it.

**Definition.** Take fixed endmember salinities $S_A<S_B$ and tracer concentrations $C_A,C_B$. Use the [mass fraction of a solute](../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/mass-fraction.md): divide dissolved salt mass by total seawater sample mass in the same mass unit. Multiplying that fraction by 1000 gives the salinity used here in g/kg. Report tracer amount per kilogram of the same sample (for example, µmol/kg). Use these bases for both endmembers and the bottle. This ideal conservative salinity is **not** a raw conductivity reading or a Practical Salinity value relabeled g/kg. Equal densities and additive volumes are not required.

For bottle salinity $S_A\le S\le S_B$ and observed concentration $C_{\rm obs}$, define the B fraction, conservative prediction and **mixing residual** by

$$
f_B=\frac{S-S_A}{S_B-S_A},\qquad
C_{\rm mix}=(1-f_B)C_A+f_B C_B,\qquad
R=C_{\rm obs}-C_{\rm mix}.
$$

The A fraction is $1-f_B$. The fractions are dimensionless; the prediction and residual have the tracer's units. Negative $R$ means *less than the prediction*, not a negative concentration or a measured removal rate.

## Expansion

Statement prerequisites:

- [Mass fraction of a solute](../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/mass-fraction.md).
- [Recover two normalized weights from their mean](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md).

Proof prerequisites:

- [Mass fraction of a solute](../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/mass-fraction.md).
- [Recover two normalized weights from their mean](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md).

## Sources

- H. A. Dijkstra, *Dynamical Oceanography*, ch. 1, [exercise 1.1(a–b), “Mixing,” solution v2](https://www.staff.science.uu.nl/~dijks101/DO/solution_1.1.pdf). Use the initial density-times-volume mass and salt balances, *before* the equal-density approximation for volume fractions. The exercise's straight-line construction is for temperature and salinity; the conserved second quantity here is tracer amount.
- [*Application of multi-regression machine learning algorithms to solve ocean water mass mixing in the Atlantic Ocean*](https://doi.org/10.3389/fmars.2022.904492), Introduction, the displayed mixing-plus-residual equation and the following conservative OMP balance. Here there are exactly two specified source waters and independently specified tracer values; no regression coefficients are estimated.
- Segar, [*Introduction to Ocean Sciences*, 6th ed., §8.15](https://geo.libretexts.org/@go/page/45577), “Conservative and Nonconservative Properties” and “TS Diagrams,” for the scientific interpretation and the contrast with three-water mixing.
