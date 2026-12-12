# Convergence of iterative proportional fitting to the hierarchical log-linear MLE

Iterative proportional fitting converges to the I-projection of the starting table onto the tables with prescribed margins; from the uniform table this limit is the maximum likelihood estimate of the hierarchical log-linear model.

**Theorem (convergence of iterative proportional fitting).** Let $\mathcal X=\prod_{v\in V}\mathcal X_v$ be a finite table, let $m\ge1$ and $A_1,\dots,A_m\subseteq V$, and let $r_j$ be probability mass functions on $\mathcal X_{A_j}$. Let $q_0$ be strictly positive and assume the linear family $\mathcal L=\{q:\ q_{A_j}=r_j\text{ for all }j\}$ of probability mass functions with the prescribed margins is nonempty. Define

$$
q_{t+1}(x)=q_t(x)\,\frac{r_{j(t)}(x_{A_{j(t)}})}{q_{t,A_{j(t)}}(x_{A_{j(t)}})},\qquad j(t)=1+(t\bmod m),
$$

with the convention $0/0=0$. Then $q_t$ converges to the unique minimizer $q^\ast$ of $D(q\,\|\,q_0)=\sum_xq(x)\log(q(x)/q_0(x))$ over $q\in\mathcal L$. If $r_j$ are the empirical margins of a table of counts and $q_0$ is uniform, $q^\ast$ is the maximum likelihood estimate of the hierarchical log-linear model with generating class $\{A_1,\dots,A_m\}$ in its closure (the extended estimate); it is the estimate in the open model whenever $q^\ast>0$.

## Expansion

Each step is the I-projection onto the linear family with one prescribed margin, and the Pythagorean identity $D(q\|q_t)=D(q\|q_{t+1})+D(q_{t+1}\|q_t)$ for $q$ in that family shows that $D(q^\ast\|q_t)$ decreases by the step divergences, which therefore tend to zero; compactness then identifies every limit point as $q^\ast$. A good expansion adds pages for I-divergence projections onto linear families, the Pythagorean identity, and the identification of I-projections from the uniform table with log-linear maximum likelihood.

## Depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/exponential-families/sum-mul-inner-sub-log-le.md)

## Proof depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/exponential-families/sum-mul-inner-sub-log-le.md)
- [Closed-form maximum likelihood estimate in decomposable log-linear models](closed-form-mle-in-decomposable-log-linear-models.md)

## Sources

- I. Csiszar, *I-divergence geometry of probability distributions and minimization problems*, The Annals of Probability 3(1):146-158, 1975. Theorem 3.2 (convergence of iterative scaling to the I-projection). <https://doi.org/10.1214/aop/1176996454>
- J. N. Darroch, D. Ratcliff, *Generalized iterative scaling for log-linear models*, The Annals of Mathematical Statistics 43(5):1470-1480, 1972. Theorem 1. <https://doi.org/10.1214/aoms/1177692379>
