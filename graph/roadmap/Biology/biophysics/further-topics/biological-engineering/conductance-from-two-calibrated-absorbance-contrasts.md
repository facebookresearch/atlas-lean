# Inferring tracer conductance from two absorbance contrasts

Two optical contrasts can identify passive exchange without an absolute concentration calibration. The contrasts supply a decay rate; the two known volumes convert that rate to conductance. Zero contrast at both times supplies neither.

Take two known positive finite volumes $V_1,V_2$ and times $0\le t_1<t_2$. A single inert dye is observed in the linear Beer–Lambert range. At each time the readings are paired, exact and blank-corrected, with the same positive, constant absorptivity times path length $\kappa$ on both sides: $A_i(t)=\kappa c_i(t)$. Put $D_j=A_1(t_j)-A_2(t_j)$ and $h=(t_2-t_1)(1/V_1+1/V_2)>0$.

**Contrast-only inference.** A finite $G\ge0$ is compatible with the two contrasts under closed passive exchange exactly when $D_2=D_1e^{-Gh}$. There are three cases:

- If $D_1=D_2=0$, all nonnegative conductances fit.
- If both are nonzero with the same sign and $|D_2|\le |D_1|$, exactly one conductance fits: $G=\ln(D_1/D_2)/h$. In particular, equal **nonzero** contrasts identify $G=0$.
- Otherwise none fits. This includes a change of sign, a single zero, or growth in absolute contrast.

Indeed $D_j=\kappa(c_1(t_j)-c_2(t_j))$, so the common optical factor cancels by the contrast relaxation law. As $G$ ranges over the finite nonnegative reals, $e^{-Gh}$ takes every value in $(0,1]$ exactly once. The logarithm is applied only to a positive, dimensionless ratio.

These cases test the two **differences**, not all four readings. For example, adding the same nonzero offset to both final readings leaves $D_2$ unchanged but changes $V_1 A_1+V_2 A_2$. Constancy of this weighted sum is necessary, not sufficient, for consistency with the full model; it can be tested without knowing $\kappa$. All concentrations must also be nonnegative throughout the interval being modeled. Unequal optical factors generally give $\kappa_1 c_1-\kappa_2 c_2$, not a constant times $c_1-c_2$. Even under common optical response, conductance is the product of barrier area and permeability; the data do not identify the two factors separately.

## Depends on

- [Beer–Lambert law](../../../biochemistry/molecular-foundations/biomolecular-measurement/beer-lambert-law.md)
- [Exponential relaxation of the two-reservoir contrast](exponential-relaxation-of-two-reservoir-contrast.md)

## Proof depends on

- [Beer–Lambert law](../../../biochemistry/molecular-foundations/biomolecular-measurement/beer-lambert-law.md)
- [Exponential relaxation of the two-reservoir contrast](exponential-relaxation-of-two-reservoir-contrast.md)

## Sources

- IUPAC, [Beer–Lambert law](https://doi.org/10.1351/goldbook.B00626), for the monochromatic concentration-to-absorbance model.
- Wright State University, [BME 422 Engineering Biophysics, lectures 3–4](http://cecs.wright.edu/~dkender/bme422/Lecture_34Spring2012.pdf), “Two Compartment (Closed System Example),” for exponential relaxation. The logarithmic inference above follows by combining these two models; it is not an experimental estimate reported by either source.
