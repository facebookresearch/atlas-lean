# Benet-Galeazzi noncompartmental steady-state volume theorem

For a linear mammillary model with central elimination, the steady-state volume of distribution follows from plasma moments alone, $V_{ss}=D\,\mathrm{AUMC}/\mathrm{AUC}^2$ after a bolus, with a simple correction for infusions, without fitting a compartmental model.

Let drug disposition be a linear mammillary compartment model with elimination only from the central compartment, and let $C(t)$ be the plasma concentration after an intravenous bolus dose $D>0$, with $\mathrm{AUC}=\int_0^\infty C\,dt>0$ and $\mathrm{AUMC}=\int_0^\infty tC\,dt<\infty$. Let $V_{ss}$ be the ratio of the total amount in the body to the plasma concentration at steady state under constant infusion.

**Theorem (Benet and Galeazzi, 1979).** Under the hypotheses above

$$
V_{ss}=\frac{D\,\mathrm{AUMC}}{\mathrm{AUC}^2}=\mathrm{CL}\cdot\mathrm{MRT},\qquad \mathrm{CL}=\frac{D}{\mathrm{AUC}},\quad \mathrm{MRT}=\frac{\mathrm{AUMC}}{\mathrm{AUC}},
$$

and if the same total dose is given as a zero-order infusion of duration $T>0$, with moments computed from the start of the infusion, then $V_{ss}=D\,\mathrm{AUMC}/\mathrm{AUC}^2-DT/(2\,\mathrm{AUC})$.

## Depends on

None.

## Proof depends on

- [Transit time and mean age at equilibrium](../../tracer-kinetics-and-the-central-volume-principle/transit-times-and-mean-ages-of-compartmental-systems/transit-time-and-mean-age-at-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady-state volume of distribution of a linear mammillary model with central elimination
2. Moment identities from the Laplace transform of the plasma impulse response
3. Noncompartmental formula for bolus dosing and its correction for a zero-order infusion of finite duration

## Sources

- [L. Z. Benet and R. L. Galeazzi, *Noncompartmental determination of the steady-state volume of distribution*, J. Pharm. Sci. 68 (1979), 1071-1074](https://doi.org/10.1002/jps.2600680845)
