# Equilibrium vacancy fraction in the dilute regime

Fix a positive site count $N>0$, absolute temperature $T>0$, dimensionless prefactor $A>0$, formation enthalpy per vacancy $H_v>0$ and Boltzmann constant $k_B>0$. In the dilute equilibrium model, define the mean vacancy fraction and count by

$$
x_v=A\exp\left(-\frac{H_v}{k_BT}\right),
\qquad n_v=Nx_v.
$$

Here $H_v$ is energy per vacancy, not molar enthalpy; $H_v$ and $k_BT$ use the same energy unit. The exponential is the [Boltzmann factor at an absolute temperature](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/boltzmann-factor.md), with energy already divided by the Boltzmann constant, $E=H_v/k_B$, expressed in kelvin, and absolute temperature $T$ also in kelvin. The prefactor $A$ is outside this factor. The count $n_v$ is a real-valued mean, not necessarily an integer; no probability distribution over defect configurations is specified.

## Units and well-definedness

The exponent is dimensionless. A molar formation enthalpy would instead pair with the gas constant $R$; that convention is not used here. The denominator $k_BT$ is positive, so the expressions are defined. Positivity of $A$, $N$ and the exponential gives $x_v>0$ and $n_v>0$. Since $N>0$, the equivalent relation is $n_v/N=x_v$.

## Scope

This is the source's dilute-defect model, not an exact concentrated-defect occupation law. The formula alone does not ensure $x_v<1$ for arbitrary positive parameter values; its physical interpretation must not be extrapolated to a prediction comparable to or larger than the entire site population. No additional cutoff parameter is part of the definition.

## Depends on

- [Boltzmann factor at an absolute temperature](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/boltzmann-factor.md)

## Proof depends on

None.

## Sources

- [MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry, Fall 2010, archived Lecture Notes #6 "The Imperfect Solid State"](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/128d0c6d4b746a7866e75600347e12cd_MIT3_091SCF09_aln06.pdf), p. 4, equation (2): $n_d=A N e^{-\Delta H_d/(kT)}$. The source uses sites per mole; the same ratio expresses the model for a positive total site count. Page 6 discusses the small vacancy populations for which this model is used.
