# Equilibrium vacancy fraction in the dilute regime

Fix a positive site count $N>0$, absolute temperature $T>0$, dimensionless prefactor $A>0$, formation enthalpy per vacancy $H_v>0$ and Boltzmann constant $k_B>0$. In the dilute equilibrium model, the [vacancy fraction](../vacancy-fraction.md) $x_v$, the prefactor $A$ times the [Boltzmann factor at an absolute temperature](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/boltzmann-factor.md) of the energy $E=H_v/k_B$ at $T$, and the [mean vacancy count](../vacancy-count.md) $n_v=Nx_v$ are

$$
x_v=A\exp\left(-\frac{H_v}{k_BT}\right),
\qquad n_v=AN\exp\left(-\frac{H_v}{k_BT}\right).
$$

Here $H_v$ is energy per vacancy, not molar enthalpy; $H_v$ and $k_BT$ use the same energy unit. The energy $E=H_v/k_B$ and the absolute temperature $T$ are expressed in kelvin. The prefactor $A$ is outside the Boltzmann factor. The count $n_v$ is a real-valued mean, not necessarily an integer; no probability distribution over defect configurations and no quantitative dilution threshold is specified.

## Sources

- [MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry, Fall 2010, archived Lecture Notes #6 "The Imperfect Solid State"](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/128d0c6d4b746a7866e75600347e12cd_MIT3_091SCF09_aln06.pdf), p. 4, equation (2): $n_d=A N e^{-\Delta H_d/(kT)}$. The source uses sites per mole; the same ratio expresses the model for a positive total site count. Page 6 discusses the small vacancy populations for which this model is used.
