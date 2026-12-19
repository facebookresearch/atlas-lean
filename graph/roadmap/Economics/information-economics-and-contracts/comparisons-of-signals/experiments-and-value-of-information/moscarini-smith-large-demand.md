# Moscarini–Smith law of large demand for information

The value of many independent samples approaches the full-information value at an exponential rate set by an efficiency index, so demand for information is eventually downward sloping and logarithmic in its price.

**Setting.** Two states $\theta\in\{0,1\}$ with interior prior; a finite action set in which no action is optimal in both states; an experiment with mutually absolutely continuous, distinct signal densities $f_0,f_1$. For the stated constant-prefactor refinement assume the log-likelihood ratio is nonlattice under the Chernoff-tilted law; lattice experiments require a lattice-specific refinement. Sample-size demand is weakly decreasing in the per-draw price. Let $V(n)$ be the value of $n$ i.i.d. draws and $\bar V$ the full-information value. The efficiency index is the Chernoff coefficient

$$
\rho=\min_{t\in[0,1]}\int f_0^{\,t}f_1^{\,1-t}\in(0,1).
$$

**Theorem (Moscarini and Smith 2002).** There is a constant $b>0$ such that

$$
\bar V-V(n)=b\,n^{-1/2}\rho^{\,n}\big(1+o(1)\big)\quad(n\to\infty).
$$

Hence, at a price $c$ per draw, the optimal sample size $n^*(c)$ is eventually decreasing in $c$ and $n^*(c)/\log(1/c)\to1/\log(1/\rho)$ as $c\to0$.

## Expansion

- Express $\bar V-V(n)$ through error probabilities of the optimal likelihood-ratio test on $n$ samples.
- Apply large-deviation asymptotics with the Bahadur–Rao refinement to obtain the $n^{-1/2}\rho^n$ rate.
- Translate the asymptotic marginal value into the demand curve.

## Depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Proof depends on

- [Signal on a finite state space](../signal.md)

## Sources

- [Moscarini, G. and Smith, L. (2002). The Law of Large Demand for Information. Econometrica 70, 2351–2366](https://doi.org/10.1111/1468-0262.00378)
