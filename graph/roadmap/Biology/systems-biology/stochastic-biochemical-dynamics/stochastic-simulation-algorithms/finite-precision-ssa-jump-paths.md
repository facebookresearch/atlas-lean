# Total-variation error of finite-precision SSA jump paths

Consider the direct stochastic simulation algorithm on a countable discrete state space.
Each reaction $j \in \{1,\ldots,R\}$, with $R \ge 1$, has a fixed successor map
$T_j$ and a propensity $a_j(x) \ge 0$ at state $x$. Suppose the computed propensities
satisfy $|\hat a_j(x)-a_j(x)| \le \eta a_j(x)$ for every $j,x$, with $0 \le \eta < 1$.
Let $M = 2^b$ for an integer $b \ge 0$. Sums and comparisons are exact.

At a state $x$, suppress $x$ and write $a_0 = \sum_j a_j$ and $A_j = \sum_{i=1}^j a_i$,
with $A_0 = 0$. For $a_0 > 0$ the ideal chain takes the least $j$ with $A_j > U a_0$
for $U$ uniform on $(0,1)$. The approximate chain uses the same strict test with the
computed propensities and a uniform draw on $G = \{k/M : k=0,\ldots,M-1\}$. A draw
of $1$ would select no reaction. Each chain uses fresh independent draws and moves
to $T_j(x)$, counting even a reaction with $T_j(x)=x$ as a step. At $a_0=0$ both
chains stop and repeat the absorbing state in the recorded path.

At each nonabsorbing state let $p_j=a_j/a_0$, let $\hat p$ be the corresponding
normalized computed vector, and let $q$ and $\hat q$ be the reaction laws on $G$
with exact and computed propensities, respectively. Write $d_{\mathrm{TV}}$ for half
the sum of absolute differences of point masses. For each $j$ the number of points
of $G$ in $[A_{j-1}/a_0,A_j/a_0)$ differs from $M p_j$ by less than one. The bounds are

$$
|q_j-p_j| < 1/M, \qquad d_{\mathrm{TV}}(q,p) < R/(2M),
$$

$$
d_{\mathrm{TV}}(\hat p,p) \le \eta \le \frac{\eta}{1-\eta}, \qquad
d_{\mathrm{TV}}(\hat q,p) < R/(2M)+\eta.
$$

Start both chains at the same fixed state. Let $P_n$ and $\hat P_n$ be their laws
of the sequence of states from step $0$ through step $n$, without holding times.
With $\varepsilon = \min\{1,R/(2M)+\eta\}$, for every integer $n \ge 1$,

$$
d_{\mathrm{TV}}(\hat P_n,P_n) \le 1-(1-\varepsilon)^n.
$$

At $n=0$ the distance is zero.

## Depends on

- [Gillespie direct method (stochastic simulation algorithm)](../gillespie-direct-method.md)
- [Total variation distance on a finite set](../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-times-of-markov-chains/tv-dist.md)

## Proof depends on

- [Nonnegativity of the computed propensities](nonneg-of-rel-le.md)
- [Positivity of the computed total at a nonabsorbing state](sum-pos-of-rel-le.md)
- [Selection intervals on the positive-endpoint grid](select-eq-iff.md)
- [Grid probabilities as fractions of grid points](grid-law-eq-card-div.md)
- [Coordinate error on the positive-endpoint grid](abs-grid-law-sub-lt.md)
- [Total-variation bound for separately normalized propensities](tv-dist-normalized-le.md)
- [Existence of a maximal coupling on a finite set](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-and-couplings-on-finite-spaces/exists-maximal-coupling.md)
- [Coupling inequality on a finite set](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-and-couplings-on-finite-spaces/tv-dist-le-prob-ne.md)

## Expansion

- The strict reaction-choice error bound on the grid that includes zero and excludes one.
- A total-variation bound for finite path laws under a uniform bound on the one-step errors, including at absorbing states.

## Sources

- The [direct method](../gillespie-direct-method.md) supplies the ideal selection and stopping conventions. The strict-grid and path bounds are derived here.
