# Universal mask adoption multiplies R0 by r_t r_s

This page concerns a mask-structured SEIRD epidemic in a closed, randomly mixing population. It asks how the basic reproduction number changes when every individual wears a mask that lowers both their susceptibility and their infectiousness.

**Model.** A closed, randomly mixing population of size $N$ follows SEIRD dynamics with compartments susceptible ($S$), exposed ($E$), presymptomatic ($I_P$), asymptomatic or mild ($I_A$), symptomatic ($I_S$), recovered ($R$) and dead ($D$). Each compartment is split into mask wearers and non-wearers. A susceptible wearer has relative susceptibility $r_s \in [0,1]$ and an infectious wearer relative transmissibility $r_t \in [0,1]$ compared with non-wearers; $1 - r_s$ is the mask's *protection* and $1 - r_t$ its *containment*. The force of infection on a susceptible is therefore multiplied by $r_s$ if it wears a mask and each infectious contribution by $r_t$ if the infective wears one. $R_0$ denotes the basic reproduction number of the model when nobody wears a mask, that is, the spectral radius of its next-generation matrix. $R_0^{\mathrm{mask}}$ denotes the basic reproduction number when everybody wears a mask.

**Proposition (universal adoption).** If the whole population wears masks, the basic reproduction number is reduced by the factor $r_t r_s$:

$$R_0^{\mathrm{mask}} = r_t\, r_s\, R_0 .$$

A face covering with $5\%$ protection and $5\%$ containment reduces $R_0 = 2.5$ to $2.5 \times 0.95^2 \approx 2.26$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

When every individual wears a mask, each new infection is caused by a wearer and occurs in a wearer. Each entry of the next-generation matrix of the unmasked population is therefore multiplied by $r_s$, for the recipient's susceptibility, and by $r_t$, for the infective's transmissibility. The spectral radius of the resulting matrix is $r_t r_s R_0$. Only the product $r_s r_t$ enters, so protection and containment are interchangeable for $R_0$.

## Sources

- C. J. Worby and H.-H. Chang, "Face mask use in the general population and optimal resource allocation during the COVID-19 pandemic", Nature Communications 11 (2020) 4049, Results ("Universal face covering in public can further reduce cases"), <https://doi.org/10.1038/s41467-020-17922-x> (PMC7426871).
