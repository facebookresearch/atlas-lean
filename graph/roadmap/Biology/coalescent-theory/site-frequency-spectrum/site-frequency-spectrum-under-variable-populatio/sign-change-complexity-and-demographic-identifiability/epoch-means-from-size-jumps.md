# Mean coalescent epoch lengths from population-size jumps

Let $n\ge 2$ and $K\ge 1$ be integers. Fix a [piecewise-constant history](../piecewise-history.md) with rational start times $0=s_0<\cdots<s_{K-1}$ and positive real relative sizes $\nu_j$ on $[s_j,s_{j+1})$ for $0\le j<K$, where $s_K=\infty$. Write $\eta$ for the size function. The coalescent clock and its values at the finite breakpoints are

$$
R(t)=\int_0^t\frac{ds}{\eta(s)},\qquad
u_j=R(s_j)=\sum_{h=0}^{j-1}\frac{s_{h+1}-s_h}{\nu_h}\quad(0\le j<K).
$$

On a probability space let $X_2,\ldots,X_n$ be independent exponential random variables with respective rates $a_m=\binom{m}{2}$ for $2\le m\le n$. Put $S_k=\sum_{m=k}^n X_m$ and $S_{n+1}=0$. In the time-changed Kingman coalescent, $T_k$ is the length of the set of times $t\ge 0$ for which $S_{k+1}\le R(t)<S_k$.

For each integer $2\le k\le n$, $T_k$ is integrable and

$$
a_k\,\mathbb{E}[T_k]=\nu_0+
\sum_{j=1}^{K-1}(\nu_j-\nu_{j-1})
\sum_{m=k}^n e^{-a_m u_j}
\prod_{\substack{k\le \ell\le n\\ \ell\ne m}}
\frac{a_\ell}{a_\ell-a_m}.
$$

The sum over jumps is zero for $K=1$, and the product is one for $k=n$.

## Depends on

- [Piecewise-constant population-size history](../piecewise-history.md)
- [Size function of a piecewise-constant history](../size-fn.md)
- [Cumulative coalescence intensity](../cum-rate.md)
- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Clock and epoch lengths of the variable-size coalescent](../deterministic-coalescent-time-change.md)

## Proof depends on

- [Cumulative rate is affine on each piece](../cum-rate-piece.md)
- [Occupancy probability of a phase](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-sum-le-lt-sum-eq-hypoexp-occupan.md)
- [Survival-integral form of the first-coalescence quantity](../first-coal-mean-eq-integral.md)
- [Closed form of the first-coalescence times](../choose-two-mul-first-coal-mean.md)

## Expansion

The relation between the mean time with $k$ lineages in a sample of size $n$ and the first-coalescence means for sample sizes $k,\ldots,n$.

## Sources

- The clock and epoch conventions are those of [lineage counts and epoch lengths for piecewise-constant histories](../piecewise-constant-demography.md). The result is derived here.
