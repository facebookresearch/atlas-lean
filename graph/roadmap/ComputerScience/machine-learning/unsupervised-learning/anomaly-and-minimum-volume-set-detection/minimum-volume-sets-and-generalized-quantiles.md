# Polonik's minimum volume sets and generalized quantile processes

Empirical minimum-volume sets over a Glivenko–Cantelli class converge to the population minimum-volume sets uniformly over mass levels at which the generalized quantile function is continuous and the minimizers are well separated.

**Theorem (Polonik).** Let $X_1,X_2,\dots$ be i.i.d. from $F$ on $\mathbb R^d$ with empirical measure $F_n$, let $\mathcal C$ be a class of measurable sets and $\lambda$ Lebesgue measure. Define

$$
V(\alpha)=\inf\{\lambda(C):C\in\mathcal C,\ F(C)\ge\alpha\},\qquad V_n(\alpha)=\inf\{\lambda(C):C\in\mathcal C,\ F_n(C)\ge\alpha\},
$$

and let $C(\alpha)$, $C_n(\alpha)$ be (measurable) minimizers. Let $[a,b]\subset(0,1)$ and assume: $\mathcal C$ is a Glivenko–Cantelli class for $F$; $V$ is finite and continuous on an open interval $(a',b')\supset[a,b]$; and the minimizers are stable against approximately feasible alternatives, uniformly on $[a,b]$: for every $\eta>0$ there is $\xi>0$ with

$$
\inf_{\alpha\in[a,b]}\Big(\inf\{\lambda(C):C\in\mathcal C,\ F(C)\ge\alpha-\xi,\ d_F(C,C(\alpha))\ge\eta\}-V(\alpha)\Big)>0,
$$

with $d_F(A,B)=F(A\triangle B)$. Then, almost surely,

$$
\sup_{\alpha\in[a,b]}|V_n(\alpha)-V(\alpha)|\to0\quad\text{and}\quad\sup_{\alpha\in[a,b]}d_F\big(C_n(\alpha),C(\alpha)\big)\to0.
$$

If $F$ has a density without flat parts at the relevant levels and $\mathcal C$ contains its level sets, the minimum-volume sets are density level sets; under the source's additional entropy and regularity hypotheses, the generalized quantile process $\sqrt n(V_n-V)$ converges weakly to a Gaussian process.

## Expansion


Sandwich $V_n$: once the uniform mass error is at most $\varepsilon$, $F(C)\ge\alpha+\varepsilon$ implies $F_n(C)\ge\alpha$, while $F_n(C)\ge\alpha$ implies $F(C)\ge\alpha-\varepsilon$. Take $\varepsilon>0$ small enough for both shifted levels to lie in the continuity interval. Taking infima then gives $V(\alpha-\varepsilon)\le V_n(\alpha)\le V(\alpha+\varepsilon)$ eventually, uniformly in $\alpha\in[a,b]$; continuity of $V$ on an open interval containing $[a,b]$ closes the gap (continuity only on $[a,b]$ is not enough at the endpoint). For the minimizers: on the Glivenko–Cantelli event, an empirical minimizer $C_n(\alpha)$ satisfies $F(C_n(\alpha))\ge\alpha-\xi$ for large $n$, uniformly in $\alpha$, and has volume $V_n(\alpha)\le V(\alpha)+o(1)$; the stability condition, which concerns approximately feasible sets, then forces $d_F(C_n(\alpha),C(\alpha))<\eta$. A condition on exactly feasible sets alone is not enough, since empirically feasible sets may have slightly less than mass $\alpha$. The functional CLT linearizes $V_n-V$ around the level sets and applies empirical-process CLTs.

The [Glivenko–Cantelli condition](glivenko-cantelli-class-for-a-law.md) controls the mass error simultaneously over all candidate sets. It gives [uniform convergence of the infimum values](uniform-consistency-of-generalized-quantile-values.md) without any separation assumption: when the uniform mass error is at most $\varepsilon$, one has $V(\alpha-\varepsilon)\le V_n(\alpha)\le V(\alpha+\varepsilon)$, using continuity on a neighborhood of $[a,b]$ to control both shifts at the endpoints. Polonik’s [density criterion](continuity-of-minimum-volume-values-without-flat-density-levels.md) gives one setting in which that continuity holds. The remaining steps are to isolate how the uniform separation gap excludes approximately feasible sets that are both near optimal in volume and at least $\eta$ away from the population minimizer in $d_F$, without excluding a small population mass deficit by itself, and to state the additional hypotheses and linearization for the Gaussian process limit.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Glivenko–Cantelli class for a probability law](glivenko-cantelli-class-for-a-law.md)

## Proof depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Uniform consistency of generalized quantile values](uniform-consistency-of-generalized-quantile-values.md)
- [Continuity of minimum-volume values without flat density levels](continuity-of-minimum-volume-values-without-flat-density-levels.md)

## Sources

- W. Polonik, *Minimum volume sets and generalized quantile processes*, Stochastic Processes and their Applications 69(1) (1997), main consistency and limit theorems. <https://doi.org/10.1016/S0304-4149(97)00028-8>
