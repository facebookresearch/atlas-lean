# Sparre Andersen universal survival theorem

For any i.i.d. real random walk whose step distribution is continuous and symmetric, the survival probability $\mathbb{P}(\tau > n) = \binom{2n}{n} 4^{-n}$ is completely independent of the jump law, including heavy-tailed Lévy flights with infinite variance or infinite mean.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables whose common distribution is continuous ($\mathbb{P}(X_1 = x) = 0$ for every $x \in \mathbb{R}$) and symmetric ($X_1 \stackrel{d}{=} -X_1$). Set $S_n = \sum_{j=1}^n X_j$ and $\tau = \inf\{n \ge 1 : S_n \le 0\}$. Since $S_n$ is atomless and symmetric for every $n \ge 1$, $\mathbb{P}(S_n = 0) = 0$ and $\mathbb{P}(S_n > 0) = \frac{1}{2}$ for every $n \ge 1$.

**Generating functions.** For every complex $s$ with $|s| < 1$,

$$
\sum_{n=0}^{\infty} \mathbb{P}(\tau > n)\,s^n = \frac{1}{\sqrt{1 - s}}, \qquad \sum_{n=1}^{\infty} \mathbb{P}(\tau = n)\,s^n = 1 - \sqrt{1 - s}.
$$

**Exact closed forms.** For every integer $n \ge 0$ and every $m \ge 1$,

$$
\mathbb{P}(\tau > n) = \binom{2n}{n} 4^{-n}, \qquad \mathbb{P}(\tau = m) = \frac{1}{2m - 1}\binom{2m}{m} 4^{-m}.
$$

**Asymptotic decay and infinite mean.** By Stirling's formula, $\mathbb{P}(\tau > n) \sim (\pi n)^{-1/2}$ as $n \to \infty$, so $\tau < \infty$ almost surely while $\mathbb{E}[\tau] = +\infty$.

The continuity hypothesis is necessary: discrete lattice walks with $\mathbb{P}(S_{2k} = 0) > 0$ distinguish strict ($> 0$) and weak ($\ge 0$) survival probabilities.

## Depends on

- [Sparre Andersen generating-function identity for survival probabilities](sparre-andersen-generating-function.md)

## Proof depends on

- [Sparre Andersen generating-function identity for survival probabilities](sparre-andersen-generating-function.md)

## Sources

- E. Sparre Andersen, *On the fluctuations of sums of random variables II*, Math. Scand. 2 (1954), 195–223, [Math. Scand.](https://doi.org/10.7146/math.scand.a-10407).
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
- S. N. Majumdar, *Universal first-passage properties of discrete-time random walks and Lévy flights on a line: Statistics of the global maximum and records*, Physica A 389 (2010), 4299–4316, [DOI](https://doi.org/10.1016/j.physa.2010.01.021).
