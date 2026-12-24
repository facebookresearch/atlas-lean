# Conditional-resampling estimator of the chain-ladder prediction error

Let $X_{k,j}$ be cumulative payments of accident year $k = 1, \dots, K$ after development year $j = 0, \dots, J$, where $X_{k,0}$ is a given initial amount (the source suggests the premium of accident year $k$), observed on the upper trapezoid $\mathcal D_K$ $= \{X_{k,j} : 1 \le k \le K,\ 1 \le j \le \min(J, K - k + 1)\}$. Write $k^* = K - k + 1$; the last observed development year of accident year $k$ is $\min(J, k^*)$. The chain-ladder consistent time series model assumes that accident years are independent and

$$X_{k,j} = f_{j-1} X_{k,j-1} + \sigma_{j-1}\sqrt{X_{k,j-1}}\,\varepsilon_{k,j}, \qquad 1 \le j \le J,$$

with constants $f_{j-1}$ and $\sigma_{j-1} > 0$ and independent $\varepsilon_{k,j}$ with $\mathbb E[\varepsilon_{k,j}] = 0$ and $\mathbb E[\varepsilon_{k,j}^2] = 1$. With $S_{j-1} = \sum_{k=1}^{K-j+1} X_{k,j-1}$, the chain-ladder factors are $\hat f_{j-1} = \sum_{k=1}^{K-j+1} X_{k,j}/S_{j-1}$, the variance parameters are estimated by

$$\hat\sigma^2_{j-1} = \frac{1}{K-j}\sum_{k=1}^{K-j+1} X_{k,j-1}\bigl(X_{k,j}/X_{k,j-1} - \hat f_{j-1}\bigr)^2,$$

and, for $1 \le k \le K$ and $k^* < j \le J$, the future amount $X_{k,j}$ is estimated by $\hat X_{k,j} = X_{k,k^*} \hat f_{k^*} \cdots \hat f_{j-1}$; in the last display $\hat X_{k,k^*}$ stands for the observed amount $X_{k,k^*}$. Throughout, $K \ge J$. The display for $\hat\sigma^2_{j-1}$ is used for $1 \le j \le J - 1$, and for the last variance parameter $\sigma^2_{J-1}$ (the case $j = J$) only when $K > J$. When $K = J$, the case in which the observations form a triangle, $\hat\sigma^2_{J-1}$ denotes instead an estimate of $\sigma^2_{J-1}$ chosen in another way, which the estimator below takes as given. The displays are used only where their denominators do not vanish: the amounts $X_{k,j-1}$ in the ratios $X_{k,j}/X_{k,j-1}$, the sums $S_l$ with $0 \le l \le J - 1$, and the factors $\hat f_l$ and the amounts $\hat X_{k,l}$ that occur in the last display are assumed to be nonzero.

The conditional-resampling estimator of the conditional mean square error of prediction of a single accident year $k$, for $k^* < j \le J$, is

$$\widehat{\mathbb E}\bigl[(\hat X_{k,j} - X_{k,j})^2 \bigm| \mathcal D_K\bigr] = \hat X_{k,j}^2 \sum_{l=k^*}^{j-1} \frac{\hat\sigma_l^2}{\hat X_{k,l}\, \hat f_l^2} + X_{k,k^*}^2 \Bigl(\prod_{l=k^*}^{j-1}\Bigl(\hat f_l^2 + \frac{\hat\sigma_l^2}{S_l}\Bigr) - \prod_{l=k^*}^{j-1} \hat f_l^2\Bigr),$$

the first term estimating the process variance and the second the conditional estimation error. The conditionally resampled factors are $\hat f^{\mathcal D_K}_{j-1} = \sum_k Z_{k,j}/S_{j-1}$, factors recomputed from resampled observations $Z_{k,j}$ $= f_{j-1} X_{k,j-1}$ $+ \sigma_{j-1}\sqrt{X_{k,j-1}}\,\tilde\varepsilon_{k,j}$, with $\tilde\varepsilon_{k,j}$ independent copies of $\varepsilon_{k,j}$ and the observed $X_{k,j-1}$ kept fixed.

## Remarks

The source's claims beyond the statement above. For $K = J$ the source says that $\sigma^2_{J-1}$ can be estimated in more than one way and points to an earlier article for this (Remarks 3.1, third item, p. 527). In its example, a triangle with ten accident years and ten development years, it takes its estimate of $\sigma^2_9$ from a formula of that article (Section 5, p. 541). The source also notes that the model allows negative cumulative payments in theory, and that the errors could be redefined, given $X_{k,j-1}$, with mean zero and variance one so that $X_{k,j}$ stays positive (Remarks 2.2, third item, p. 526).

## Depends on

- [Factor](../../chain-ladder-completion-of-a-run-off-triangle/factor.md): chain-ladder factors.
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): independent accident years and errors.
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): moment assumptions on the errors.
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): the estimated quantity, a conditional expectation given the observations $\mathcal D_K$.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Buchwalder, H. Bühlmann, M. Merz and M. V. Wüthrich, "The mean square error of prediction in the chain ladder reserving method (Mack and Murphy revisited)", *ASTIN Bulletin* 36(2):521–542, 2006, <https://doi.org/10.2143/AST.36.2.2017933>, Section 1.1 (the two cases $K > J$, a trapezoid, and $K = J$, a triangle), Section 2 (time series model (T1)–(T2); (2.1) to (2.3), where $k^* = K - k + 1$ is introduced, p. 524), Section 3 ((3.2) with the range printed in front of it, and the third item of Remarks 3.1 for the last variance parameter), Section 4 ((4.1), with the range $1 \le k \le K$ and $K - k + 1 < j \le J$ printed after it, pp. 527 and 528; (4.8), whose sum starts at $l = K - k + 1$, p. 529), Section 4.1 (Approach 3, (T1')–(T2'), (4.17)–(4.22)), Result 4.1, formula (4.25), and Section 5 (the example, a triangle with $K = J = 10$). The source prints no condition under which the denominators of (2.2), (3.2) and (4.25) are nonzero; this page assumes it. The earlier article mentioned under Remarks is the source's reference [2], T. Mack, *ASTIN Bulletin* 23(2):213–225, 1993 (not read; unverified).
