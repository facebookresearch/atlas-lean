# Equilibrium vacancy fraction in the dilute regime

The dilute equilibrium model describes the mean fraction of vacant atomic sites by a thermally activated exponential. It retains a material-dependent prefactor and uses formation enthalpy per vacancy with the Boltzmann constant.

## Definition

**Data.** Fix real parameters

- $N > 0$, the number of potential atomic sites in the crystal;
- $T > 0$, the absolute temperature;
- $A > 0$, a dimensionless prefactor;
- $H_v > 0$, the formation enthalpy of one vacancy, an energy per vacancy;
- $k_B > 0$, the Boltzmann constant.

**Units.** $H_v$ and $k_B T$ are expressed in the same energy unit, so the exponent is dimensionless. Because $H_v$ is an energy per vacancy, the scale is $k_B T$. A molar formation enthalpy would instead pair with the gas constant $R$; that convention is not used here.

Define the model's equilibrium vacancy fraction and mean vacancy count by

$$
x_v = A \exp\left(-\frac{H_v}{k_B T}\right),
\qquad n_v = N x_v.
$$

Since $N>0$, the equivalent relation is $n_v/N=x_v$. The predicted count $n_v$ is a real-valued mean population, not necessarily an integer. No probability distribution over defect configurations is specified.

The denominator $k_B T$ is positive, so the expressions are defined, and positivity of $A$, $N$ and the exponential gives $x_v>0$ and $n_v>0$.

## Scope

This is the source's dilute-defect model, not an exact concentrated-defect occupation law. The formula alone does not ensure $x_v<1$ for arbitrary positive parameter values; its physical interpretation must not be extrapolated to a prediction comparable to or larger than the entire site population. No additional cutoff parameter is part of the definition.

## Depends on

None.

## Proof depends on

None.

## Sources

- [MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry, Fall 2010, archived Lecture Notes #6 "The Imperfect Solid State"](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/128d0c6d4b746a7866e75600347e12cd_MIT3_091SCF09_aln06.pdf), p. 4, equation (2): $n_d=A N e^{-\Delta H_d/(kT)}$. The source uses sites per mole; the same ratio expresses the model for a positive total site count. Page 6 discusses the small vacancy populations for which this model is used.
