# Arino–van den Driessche multi-city epidemic model

In a model where residents of each city travel to every other city and return, tracked by residence and current location, the residence–location population converges to a unique positive equilibrium, and the disease-free state is locally stable exactly when the next-generation reproduction number is below one.

Let $n\ge 2$ cities be indexed by $i$; residents of city $i$ are recruited at home at constant rate $B_i>0$, die at rate $d_i>0$ wherever they are, leave home at rate $g_i>0$ for city $j\ne i$ with probability $m_{ji}>0$, $\sum_{j\ne i}m_{ji}=1$, and return from $j$ at rate $r_{ij}>0$. The numbers $N_{ij}$ of residents of $i$ present in $j$ satisfy $\dot N_{ii}=B_i-(d_i+g_i)N_{ii}+\sum_{j\ne i}r_{ij}N_{ij}$ and $\dot N_{ij}=g_im_{ji}N_{ii}-(r_{ij}+d_i)N_{ij}$ for $j\ne i$, and SIS or SIR dynamics with standard incidence act within each location, where individuals present in a city mix.

**Theorem (Arino and van den Driessche, 2003).** Under the hypotheses above, every solution of the population equations converges to a unique equilibrium $(N_{ij}^*)$ with all $N_{ij}^*>0$, and at the disease-free equilibrium with these sizes the basic reproduction number

$$
R_0=\rho\bigl(FV^{-1}\bigr)
$$

(with $F$ and $V$ the new-infection and transition matrices of the infected residence–location compartments) satisfies: the disease-free equilibrium is locally asymptotically stable if $R_0<1$ and unstable if $R_0>1$; travel can make $R_0>1$ even when every isolated city has reproduction number below one, and conversely.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Residence-location compartment model and global convergence of the population equilibrium.
2. Next-generation construction of $R_0$ for the multi-city system.
3. Local threshold behaviour and examples where travel changes persistence.

## Sources

- [J. Arino and P. van den Driessche, *A multi-city epidemic model*, Mathematical Population Studies 10 (2003), 175-193](https://doi.org/10.1080/08898480306720)
