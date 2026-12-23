# Density of the time to reach $k-1$ lineages

Consider Kingman's coalescent for a sample of $n\ge 2$ lineages. At backward time $t\ge 0$ each pair merges at rate $1/\eta(t)$, where the deterministic size $\eta$ is positive and $1/\eta$ is locally integrable. Assume the [clock](../cum-rate.md) $R_\eta(t)=\int_0^t ds/\eta(s)$ tends to infinity as $t\to\infty$.

For each integer $2\le j\le n$, let $T_{n,j}$ be the [time with $j$ lineages](../deterministic-coalescent-time-change.md). For an integer $2\le k\le n$, let

$$
D_{n,k}=\sum_{j=k}^n T_{n,j}
$$

be the time from sampling until the merger that leaves $k-1$ lineages. Write $f^0_{n,k}$ for the density of this time when $\eta\equiv 1$. For $k\le m\le n$, put $r_m=\binom m2$ and write

$$
q_m(t)=\frac{r_m}{\eta(t)}\exp\bigl(-r_m R_\eta(t)\bigr)
$$

for the density of the first merger time in a sample of $m$ lineages under the same history $\eta$. Use the [partial-fraction coefficients](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/hypoexp-coeff.md) for the rates $r_k,\ldots,r_n$:

$$
A^n_{mk}=\prod_{\substack{k\le l\le n\\l\ne m}}\frac{r_l}{r_l-r_m}.
$$

Then $D_{n,k}$ has density $f_{n,k}$ given for almost every $t>0$ by

$$
f_{n,k}(t)=\frac{f^0_{n,k}(R_\eta(t))}{\eta(t)}
=\sum_{m=k}^n A^n_{mk}\,q_m(t).
$$

For $k=n$ the product is empty and equals $1$.

## Depends on

- [Clock and epoch lengths of the variable-size coalescent](../deterministic-coalescent-time-change.md)
- [Cumulative coalescence intensity](../cum-rate.md)
- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Partial-fraction coefficient of the hypoexponential law](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/hypoexp-coeff.md)

## Proof depends on

- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- A. Polanski, A. Szczesna, M. Garbulowski and M. Kimmel, *Coalescence computations for large samples drawn from populations of time-varying sizes*, PLOS ONE 12(2) (2017), e0170701, doi:10.1371/journal.pone.0170701 (PMC5295683.1), Fig. 1 and Results, p. 3; Methods, pp. 12–13, eqs. (9)–(15), and p. 16, eqs. (31)–(34). Their $N$, $g$, $S_j$ and $T_k$ are $\eta$, $R_\eta$, $T_{n,j}$ and $D_{n,k}$ here. The text following (14) identifies $A^n_{mk}$ as the coefficients in the partial-fraction expansion of (13).
- ATLAS, `ProbabilityTheory.hasLaw_sum_hypoexpMeasure`, `ProbabilityTheory.hypoexpPDFReal` and `ProbabilityTheory.hypoexpCoeff` in `MathlibExt.Probability.Distributions.Hypoexponential`: density of a sum of independent exponentials with distinct positive rates and the explicit product for its coefficients. Here the $n-k+1$ rates are $u_i=r_{k+i}$ for $0\le i\le n-k$, and $A^n_{mk}$ uses index $i=m-k$.
