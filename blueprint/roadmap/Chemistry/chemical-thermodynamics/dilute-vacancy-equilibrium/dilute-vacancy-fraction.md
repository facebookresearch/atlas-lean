# Equilibrium vacancy fraction in the dilute regime

A model for the expected fraction of empty atomic sites in a crystal at fixed absolute temperature. The fraction is an Arrhenius-type expression in the per-vacancy formation enthalpy and the Boltzmann constant, and is applied only where it stays below a fixed small threshold.

## Definition

**Data.** Fix real parameters

- $N > 0$, the number of potential atomic sites in the crystal;
- $T > 0$, the absolute temperature;
- $A > 0$, a dimensionless prefactor (kept as a parameter, not set to $1$);
- $H_v > 0$, the formation enthalpy of one vacancy, an energy per vacancy (per atom);
- $k_B > 0$, the Boltzmann constant;
- $\delta$ with $0 < \delta < 1$, a fixed dilute-regime threshold.

**Units.** $H_v$ and $k_B T$ are expressed in the same energy unit (for example both in eV, with $k_B$ in eV/K, or both in J, with $k_B$ in J/K), so the exponent below is dimensionless. Because $H_v$ is an energy per vacancy, the scale is $k_B T$. The molar gas constant $R$ is not used; it would pair only with a molar enthalpy, which this page does not use.

**Dilute-regime hypothesis.** The model is applied only at parameter values $(A, H_v, k_B, T)$ satisfying

$$
A \exp\left(-\frac{H_v}{k_B T}\right) \le \delta .
$$

The model is not asserted at temperatures or parameter values outside this condition.

**Definition.** Under the hypotheses above, the *equilibrium vacancy fraction* is

$$
x_v = A \exp\left(-\frac{H_v}{k_B T}\right),
$$

and the *expected equilibrium vacancy count* $n_v$ is the real number defined by

$$
\frac{n_v}{N} = x_v, \qquad \text{equivalently} \qquad n_v = N A \exp\left(-\frac{H_v}{k_B T}\right).
$$

Here $n_v$ is the model's mean population: it is a nonnegative real number and need not be an integer. No probability distribution over defect configurations is specified. The cutoff $\delta$ must be chosen small compared with $1$ for the dilute approximation; the inequality $\delta<1$ alone is only a range guard, not a physical validity test. The source supplies no universal numerical cutoff.

**Well-definedness.** The only denominators are $N$ and $k_B T$. Both are nonzero because $N > 0$, $k_B > 0$ and $T > 0$, so $k_B T > 0$.

**Range.** Since $A > 0$ and the exponential is positive, $x_v > 0$. The dilute-regime hypothesis gives $x_v \le \delta < 1$. Hence

$$
0 < x_v \le \delta < 1, \qquad 0 < n_v \le \delta N < N,
$$

so the model never predicts that every site, or more than every site, is vacant.

## Depends on

None.

## Proof depends on

None.

## Sources

- [MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry, Fall 2010, archived Lecture Notes #6 "The Imperfect Solid State", equation (2)](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/128d0c6d4b746a7866e75600347e12cd_MIT3_091SCF09_aln06.pdf)
