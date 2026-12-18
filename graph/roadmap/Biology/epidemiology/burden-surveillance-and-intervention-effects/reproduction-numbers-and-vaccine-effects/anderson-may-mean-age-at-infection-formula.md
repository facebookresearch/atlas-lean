# Anderson–May mean age at infection formula R0 = 1 + L/A

In an endemic SIR infection in a stationary population with constant force of infection $\lambda$ and exponential survival with mean lifespan $L$, $R_0=1+L/A$ when $A=1/\lambda$ is the mean waiting time to infection, and $R_0=L/\bar a$ when $\bar a$ is the mean age at infection among those infected before death.

Let a stationary population have per-capita birth and death rate $\mu>0$, so lifespans are exponential with mean $L=1/\mu$, and let an SIR infection with lifelong immunity have basic reproduction number $R_0>1$. At the endemic equilibrium the susceptible fraction is $1/R_0$ and the force of infection is constant, $\lambda=\mu(R_0-1)>0$. Define $A=1/\lambda$, the mean time to infection in the absence of mortality, and $\bar a=\mathbb{E}[\text{age at infection}\mid\text{infected before death}]$; since infection and death are independent exponential clocks, the conditional age at infection has density $(\lambda+\mu)e^{-(\lambda+\mu)t}$, so $\bar a=1/(\lambda+\mu)$.

**Theorem (Anderson and May, 1983).** Under the hypotheses above,

$$
R_0=1+\frac{L}{A},\qquad R_0=\frac{L}{\bar a}.
$$

Under rectangular survival, in which every individual lives exactly to age $L$ and the force of infection is constant, the fraction ever infected is $1-e^{-\lambda L}$ and the endemic condition gives $R_0=\lambda L/(1-e^{-\lambda L})$, so $R_0\approx\lambda L=L/A$ when $\lambda L\gg 1$; these identities convert age-serological estimates of $\lambda$ into $R_0$ and the critical coverage $1-1/R_0$.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Endemic SIR equilibrium with births and deaths and its force of infection.
2. Average age at infection $A=1/\lambda$ and the formula $R_0=1+L/A$ under exponential survival.
3. Rectangular survival computation and the approximation $R_0\approx L/A$.

## Sources

- [R. M. Anderson and R. M. May, *Vaccination against rubella and measles: quantitative investigations of different policies*, Journal of Hygiene 90 (1983), 259-325](https://doi.org/10.1017/S002217240002893X)
