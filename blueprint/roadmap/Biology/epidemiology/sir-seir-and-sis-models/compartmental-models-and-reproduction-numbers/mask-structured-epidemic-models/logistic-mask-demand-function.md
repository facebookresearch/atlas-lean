# Logistic mask demand function

This page concerns the supply-and-demand variant of a mask-structured SEIRD epidemic model, in which individuals move between wearing and not wearing masks over time. It describes how the demand for masks among healthy and asymptomatic individuals responds to the number of reported symptomatic cases.

**Model.** A closed, randomly mixing population of size $N$ follows SEIRD dynamics with compartments susceptible ($S$), exposed ($E$), presymptomatic ($I_P$), asymptomatic or mild ($I_A$), symptomatic ($I_S$), recovered ($R$) and dead ($D$). Each compartment is split into mask wearers and non-wearers. In the supply-and-demand variant, masks are produced at a given rate, and a mask must be continually acquired to remain a wearer. Non-wearers acquire masks at a rate that depends on current supply and on demand. $\omega_A$ denotes the per-capita demand of healthy and asymptomatic individuals, and $I_S$ denotes the number of reported symptomatic cases. In the formula below, $e$ is the base of the natural exponential.

**Definition (demand function).** In the supply-and-demand variant, the per-capita demand of healthy and asymptomatic individuals depends on reported symptomatic cases through the logistic function

$$\omega_A = \frac{1}{1 + e^{-k_1(I_S - k_2)}},$$

with $k_1$ the rate of demand increase and $k_2$ the number of reported cases at which half the population seeks masks.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. J. Worby and H.-H. Chang, "Face mask use in the general population and optimal resource allocation during the COVID-19 pandemic", Nature Communications 11 (2020) 4049, Methods ("Supply & demand model", Eq. (1)), <https://doi.org/10.1038/s41467-020-17922-x> (PMC7426871).
