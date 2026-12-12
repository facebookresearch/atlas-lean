# Heckman-Honore empirical content of the Roy model

Heckman and Honore determined what the Roy self-selection model can reveal: under log-normality the joint skill distribution is identified from one cross-section, with sufficiently varying sector-specific regressors it is identified nonparametrically, and without them the model has no testable content.

**Setting.** Two sectors with potential log wages $W_k=g_k(x)+U_k$, $k=1,2$; agents choose $D=1\{W_1\ge W_2\}$ and we observe $D$, $W=DW_1+(1-D)W_2$ and regressors $x$, with $(U_1,U_2)$ independent of $x$ and continuously distributed. The object of interest is the joint law of $(W_1,W_2)$ given $x$.

**Theorem (Heckman and Honore 1990).** (i) If $(U_1,U_2)$ is bivariate normal, the joint law of $(W_1,W_2)$ is identified from the distribution of $(D,W)$ in a single cross-section without regressors. (ii) If $g_1,g_2$ vary through regressors so that $(g_1(x),g_2(x))$ has support $\mathbb{R}^2$, the joint distribution of $(U_1,U_2)$ and the functions $g_1,g_2$ (up to location normalizations) are nonparametrically identified, using

$$
\Pr(D=1,\ W\le w\mid x)=\Pr\big(U_1\le w-g_1(x),\ U_2-U_1\le g_1(x)-g_2(x)\big).
$$

(iii) Without regressors and with no restrictions on the joint skill law beyond continuity, every observed law of $(D,W)$ having absolutely continuous sector-specific wage subdistributions can be rationalized by the Roy model: draw $(D,W)$ from that law and set the chosen-sector skill equal to $W$ and the other skill equal to $W-E$, with $E$ independent of $(D,W)$ and continuously distributed on $(0,1)$. The construction does not impose independence of the two skills.

## Expansion

- Derive the observed sector-specific wage distributions as truncated marginals of the joint law.
- Under normality, recover the parameters from the truncated normal moments, generalizing the control-function selection correction.
- With large-support regressors, take limits in which one sector is almost surely chosen to recover marginals and then the joint law.
- Construct, for any observed law, an independent-skills Roy model reproducing it.

## Depends on

None.

## Proof depends on

None.

## Sources

- [J. J. Heckman and B. E. Honore, The Empirical Content of the Roy Model, Econometrica 58 (1990), 1121ff.](https://doi.org/10.2307/2938303)
