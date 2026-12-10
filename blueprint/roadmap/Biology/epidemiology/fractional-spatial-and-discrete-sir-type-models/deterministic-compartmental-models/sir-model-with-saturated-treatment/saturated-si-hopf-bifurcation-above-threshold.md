# Saturated SI: Hopf bifurcation above threshold

This page is about the SI model with saturated treatment. This model is the reduced SIR dynamics with a treatment term that has a limited capacity. The page asks whether the endemic equilibrium above threshold can lose stability through a Hopf bifurcation as the transmission rate $\beta$ grows.

Consider the reduced SIR dynamics with recruitment $A>0$, natural death $d>0$, mass-action transmission $\beta>0$, and removal of infecteds by death, disease mortality and natural recovery at total rate $\delta=d+\alpha+n$. Here $\alpha$ is the disease-induced death rate and $n$ is the natural recovery rate. Add a saturating treatment term $bI/(I+b)$ with capacity parameter $b>0$, the number of treatment beds:

$$
\dot S=A-dS-\beta IS,\qquad \dot I=\beta IS-\delta I-\frac{bI}{I+b},
$$

where $S$ and $I$ are the numbers of susceptible and infected individuals. Let

$$
R_0=\frac{\beta A}{d(\delta+1)}.
$$

The parameter $\beta$ varies and all other parameters are fixed. Let $\beta_0=(\delta+1)d/A$, the value of $\beta$ with $R_0=1$. The disease-free equilibrium is $E_0=(A/d,0)$. Endemic equilibria $X^*=(S^*,I^*)$ with $I^*>0$ correspond to positive roots of

$$
P(I)=\delta I^2+\Big(b(\delta+1)+\frac{\delta d}{\beta}-A\Big)I+\frac{bd(\delta+1)}{\beta}(1-R_0),
$$

with $S^*=\beta^{-1}\big(\delta+b/(I^*+b)\big)$.

**Theorem.** Suppose $\frac{b(2\delta+1)}{2}<A$ and $\frac{d}{(\delta+1)\beta}<b$, and set $\Delta=A-\frac{b(2\delta+1)}{2}$ and $\beta_{\max}=\frac{(\delta+1)d}{\Delta}$. If $d\big(1+\frac{(\delta+1)b}{\Delta}\big)<\frac14$, the endemic equilibrium undergoes a Hopf bifurcation for some $\beta\in(\beta_0,\beta_{\max})$, equivalently for some $R_0\in(1,A/\Delta)$, where $\beta_0$ is the value with $R_0=1$.

So with slow demography, limited treatment capacity can also produce sustained oscillations above threshold.

## Depends on

- [Basic reproduction number from the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Saturated SI: unique endemic equilibrium if R0 > 1](saturated-si-unique-endemic-equilibrium-if-r0-1.md)

## Proof sketch

The Hopf condition comes from the trace of the Jacobian at $X^*$ changing sign while its determinant stays positive.

## Sources

- Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, "Emergence of Hopf bifurcation in an extended SIR dynamic", *PLOS ONE* 17 (2022), e0276969, <https://doi.org/10.1371/journal.pone.0276969>. Preprint version: arXiv:2107.10583 (2021), Theorem 5.3, <https://doi.org/10.48550/arXiv.2107.10583>.
