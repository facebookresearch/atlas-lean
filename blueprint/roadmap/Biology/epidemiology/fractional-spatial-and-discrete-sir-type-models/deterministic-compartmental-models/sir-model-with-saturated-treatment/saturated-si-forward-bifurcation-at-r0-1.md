# Saturated SI: forward bifurcation at R0 = 1

This page is about the SI model with saturated treatment. This model is the reduced SIR dynamics with a treatment term that has a limited capacity. The page asks under which conditions on demography and treatment capacity the bifurcation at the threshold $R_0=1$ is forward.

Consider the reduced SIR dynamics with recruitment $A>0$, natural death $d>0$, mass-action transmission $\beta>0$, and removal of infecteds by death, disease mortality and natural recovery at total rate $\delta=d+\alpha+n$. Here $\alpha$ is the disease-induced death rate and $n$ is the natural recovery rate. Add a saturating treatment term $bI/(I+b)$ with capacity parameter $b>0$, the number of treatment beds:

$$
\dot S=A-dS-\beta IS,\qquad \dot I=\beta IS-\delta I-\frac{bI}{I+b},
$$

where $S$ and $I$ are the numbers of susceptible and infected individuals. Let

$$
R_0=\frac{\beta A}{d(\delta+1)}.
$$

The disease-free equilibrium is $E_0=(A/d,0)$. Endemic equilibria $X^*=(S^*,I^*)$ with $I^*>0$ correspond to positive roots of

$$
P(I)=\delta I^2+\Big(b(\delta+1)+\frac{\delta d}{\beta}-A\Big)I+\frac{bd(\delta+1)}{\beta}(1-R_0),
$$

with $S^*=\beta^{-1}\big(\delta+b/(I^*+b)\big)$.

**Theorem.** At $R_0=1$, with $d>1/4$, the bifurcation is forward if $b>\frac{d}{(\delta+1)\beta}$.

## Depends on

- [Basic reproduction number from the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Saturated SI: unique endemic equilibrium if R0 > 1](saturated-si-unique-endemic-equilibrium-if-r0-1.md)
- [Saturated SI: no endemic equilibrium for small R0](saturated-si-no-endemic-equilibrium-for-small-r0.md)
- [Saturated SI: none or two endemic equilibria, R0 < 1](saturated-si-none-or-two-endemic-equilibria-r0-1.md)
- [Saturated SI: disease-free equilibrium stability](saturated-si-disease-free-equilibrium-stability.md)

## Proof sketch

The bifurcation direction is read off the slope of the endemic branch $I^*(R_0)$ at $R_0=1$.

## Sources

- Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, "Emergence of Hopf bifurcation in an extended SIR dynamic", *PLOS ONE* 17 (2022), e0276969, <https://doi.org/10.1371/journal.pone.0276969>. Preprint version: arXiv:2107.10583 (2021), Theorem 5.1, <https://doi.org/10.48550/arXiv.2107.10583>.
