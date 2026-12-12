# Conditional uniformity of the randomized rank

Let $(\theta_0,Y)$ have a joint probability law on standard Borel parameter and data spaces, and let $K_y$ be a regular conditional law of $\theta_0$ given $Y=y$. Fix an integer $L\ge 0$. Given $(\theta_0,Y)$, draw $\theta_1,\ldots,\theta_L$ independently from $K_Y$. Let $f$ be any measurable real-valued score on the parameter space. Take independent uniform $(0,1)$ keys $U_0,\ldots,U_L$, independent of $Y$ and the whole parameter sample jointly. Define the randomized rank of the generating draw by

$$
R^*=\#\{1\le j\le L:(f(\theta_j),U_j)<_{\mathrm{lex}}(f(\theta_0),U_0)\}.
$$

For every integer $0\le k\le L$, even when the conditional score law has atoms,

$$
\Pr(R^*=k\mid Y)=\frac{1}{L+1}\quad\text{almost surely}.
$$

## Depends on

- [Regular conditional distribution in kernel form](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Randomized rank with independent uniform keys](randomized-rank.md)

## Proof depends on

- [Conditional law of the generating parameter and posterior draws](posterior-sample-law.md)
- [Uniform randomized rank of an exchangeable sample](exchangeable-randomized-rank.md)

## Sources

- M. Modrák et al., [*Simulation-Based Calibration Checking for Bayesian Computation: The Choice of Test Quantities Shapes Sensitivity*](https://doi.org/10.1214/23-BA1404), *Bayesian Analysis* 20 (2025), §1.2 (uniform choice among tied positions) and §3.1, Theorems 3(1) and 4 (uniformity at fixed data).
- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), §2.2, equations (2.21)–(2.25) and Lemma 2.3 (lexicographic keys and their rank law).
