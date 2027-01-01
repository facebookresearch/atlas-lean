# The time-averaged reproduction number can overestimate and underestimate the periodic one

Let $T, P, Q, \delta > 0$. There are two choices of continuous $T$-periodic matrix functions $F, V \colon \mathbb R \to \mathbb R^{2 \times 2}$ that satisfy the assumptions of the [next-generation operator in a periodic environment](next-generation-operator-in-a-periodic-environment.md) and have the same averages over one period,

$$
\overline F = \frac1T \begin{pmatrix} 0 & P \\ Q & 0 \end{pmatrix}, \qquad \overline V = \frac{\delta}{T} \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},
$$

whose periodic reproduction numbers are

$$
\mathcal R_0 = \frac{\sqrt{P Q}}{1 - e^{-\delta}} \quad \text{for the first choice}, \qquad
\mathcal R_0 = \frac{\sqrt{P Q}}{e^{\delta} - 1} \quad \text{for the second}.
$$

The [reproduction number](../next-generation-matrix-and-the-basic-reproductio/r0.md) of the averaged autonomous system is $\rho(\overline F\, \overline V^{-1}) = \sqrt{P Q} / \delta$ in both cases, and

$$
\frac{\sqrt{P Q}}{e^{\delta} - 1} < \frac{\sqrt{P Q}}{\delta} < \frac{\sqrt{P Q}}{1 - e^{-\delta}} .
$$

So the averaged system underestimates the periodic reproduction number for the first choice and overestimates it for the second. For $\sqrt{P Q} = \delta$ the averaged reproduction number is $1$, while the periodic one is greater than $1$ for the first choice and less than $1$ for the second.

In both choices the two transmission rates and the two removal rates act one after the other in each period. In the first, each infected class is removed only after it has transmitted the infection; in the second, each class is removed between being infected and transmitting.

## Depends on

- [Next-generation operator and reproduction number in a periodic environment](next-generation-operator-in-a-periodic-environment.md)
- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [The periodic reproduction number and the Floquet multipliers of the infected subsystem](periodic-reproduction-number-by-floquet-multipliers.md)
- [Monodromy matrices for two orders of transmission and removal](monodromy-matrices-for-two-orders-of-transmission-and-removal.md), for the two choices and the equation $g(\lambda)=1$
- The strict inequality $1+x<e^x$ for real $x\ne0$, `Real.add_one_lt_exp` in Mathlib, for the comparison with $\delta$

## Expansion

The two choices and their monodromy matrices, as products of four elementary matrices in the two orders, have a page, listed above. It remains to find the locator of the comparison with the time-averaged system in the paper of Wang and Zhao.

## Sources

- W. Wang and X.-Q. Zhao, *Threshold dynamics for compartmental epidemic models in periodic environments*, J. Dynam. Differential Equations 20 (2008), 699–717, <https://doi.org/10.1007/s10884-008-9111-8> (not read; unverified), for the comparison of the two reproduction numbers.

The example is derived here.
