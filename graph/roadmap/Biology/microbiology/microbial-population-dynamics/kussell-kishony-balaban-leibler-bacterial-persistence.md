# Kussell-Kishony-Balaban-Leibler model of bacterial persistence as optimal bet hedging

Bacteria switching into dormant antibiotic-tolerant persister states maximize long-term growth with switching rates near the inverse durations of the growth and antibiotic periods.

Let normal cells $n$ grow at rate $\mu > 0$ in growth periods of length $T_0$ and die at rate $\mu_A > 0$ in antibiotic periods of length $T_1$, and let persister cells $p$ neither grow nor die; cells switch $n \to p$ at rate $a \ge 0$ and $p \to n$ at rate $b \ge 0$. The long-term growth rate is $\Lambda(a, b) = (T_0 + T_1)^{-1}\ln\rho\bigl(e^{M_1T_1}e^{M_0T_0}\bigr)$, where $M_0, M_1$ are the $2 \times 2$ rate matrices of the two phases and $\rho$ is the spectral radius.

**Theorem (Kussell, Kishony, Balaban and Leibler, 2005).** Switching into persistence ($a > 0$) increases $\Lambda$ compared with $a = 0$ if and only if antibiotic exposures are sufficiently frequent or long, $\mu_AT_1$ exceeding a threshold depending on $\mu T_0$; in the regime $\mu T_0 \gg 1$, $\mu_AT_1 \gg 1$, the optimal switching rates satisfy

$$
a^{\mathrm{opt}} \approx \frac{1}{T_0}, \qquad b^{\mathrm{opt}} \approx \frac{1}{T_1}.
$$

Thus persistence is a bet-hedging strategy whose optimal frequency is tuned to the statistics of the environment.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Spectral radius formula](../../../Analysis/operator-algebras/spectral-radius-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state switching model of normal and persister cells in alternating environments.
2. Long-term growth rate as the spectral radius of a product of matrix exponentials.
3. Optimal switching rates and the condition for an advantage of persistence.

## Sources

- [E. Kussell, R. Kishony, N. Q. Balaban and S. Leibler, *Bacterial persistence: a model of survival in changing environments*, Genetics 169 (2005), 1807-1814](https://doi.org/10.1534/genetics.104.035352)
