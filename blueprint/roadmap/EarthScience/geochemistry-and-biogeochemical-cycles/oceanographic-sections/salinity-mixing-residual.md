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

## Where the line comes from

Let $m_A,m_B\ge 0$ be the two source-water masses. The bottle represents a closed parcel: no other water enters, and none is lost between mixing and sampling. Its positive total mass is therefore $M=m_A+m_B$. Conservation of salt gives $MS=m_A S_A+m_B S_B$. Divide by $M$, set $f_B=m_B/M$, subtract $S_A$ and divide by the nonzero $S_B-S_A$. This is the [two-weight inverse from a mean](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md) with $m_1=S_B$, $m_2=S_A$ and $\mu=S$ in that result's notation. Its [uniqueness](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-unique.md) is algebraic; there is no isotope-abundance assumption about seawater. If the tracer amount is also conserved, its balance is $MC_{\rm obs}=m_A C_A+m_B C_B$. Dividing by the **same** $M$ gives $R=0$. Compare the [ideal mixer](../../../Chemistry/amounts-and-stoichiometry/process-material-balances/ideal-mixer-and-nonselective-splitter.md): it weights inlet compositions by steady mass flows; the bottle weights here are parcel masses.

At either endpoint the prediction is that endpoint's tracer value. Relabel the two sources if their salinities are in the opposite order. If salinities coincide, salinity cannot identify the fraction: all fractions give the same salinity. Outside the interval there is no nonnegative two-source split with those salinities; do not clip an extrapolated fraction and call it a fit. Equal tracer concentrations, in contrast, simply give a constant prediction.

## What a residual tests

With exact values, a nonzero residual rules out the **joint** model: these two representative, stable endmembers and no third source, no gain or loss of water after mixing, conservative salt and tracer on the stated mass basis, and the stated measurements. It does not single out which premise failed. With measured values, compare departures with uncertainty in the bottle **and** both endmembers before claiming an inconsistency. Agreement is necessary under the model, not proof that no other source or process was present.

## Depends on

- [Mass fraction of a solute](../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/mass-fraction.md).
- [Recover two normalized weights from their mean](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md).

## Proof depends on

- [Mass fraction of a solute](../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/mass-fraction.md).
- [Recover two normalized weights from their mean](../../../Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md).

## Sources

- H. A. Dijkstra, *Dynamical Oceanography*, ch. 1, [exercise 1.1(a–b), “Mixing,” solution v2](https://www.staff.science.uu.nl/~dijks101/DO/solution_1.1.pdf). Use the initial density-times-volume mass and salt balances, *before* the equal-density approximation for volume fractions. The exercise's straight-line construction is for temperature and salinity; the conserved second quantity here is tracer amount.
- [*Application of multi-regression machine learning algorithms to solve ocean water mass mixing in the Atlantic Ocean*](https://doi.org/10.3389/fmars.2022.904492), Introduction, the displayed mixing-plus-residual equation and the following conservative OMP balance. Here there are exactly two specified source waters and independently specified tracer values; no regression coefficients are estimated.
- Segar, [*Introduction to Ocean Sciences*, 6th ed., §8.15](https://geo.libretexts.org/@go/page/45577), “Conservative and Nonconservative Properties” and “TS Diagrams,” for the scientific interpretation and the contrast with three-water mixing.
