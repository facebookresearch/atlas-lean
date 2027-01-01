# Inverse probability of treatment weighting identifies marginal structural models

Under sequential exchangeability and positivity, weighting each subject by the inverse probability of the observed treatment history removes time-varying confounding and identifies marginal structural model parameters when the weighted estimating equation has a unique root.

**Theorem (IPTW for marginal structural models).** Let $L_0,A_0,L_1,A_1,\dots,L_K,A_K,Y$ be observed in time order, with potential outcomes $Y^{\bar a}$ for treatment histories $\bar a=(a_0,\dots,a_K)$ in a finite set, consistency $Y=Y^{\bar A}$, sequential exchangeability $Y^{\bar a}\perp\!\!\!\perp A_k\mid(\bar A_{k-1}=\bar a_{k-1},\bar L_k)$ for all $k$ and $\bar a$, and positivity $f(a_k\mid\bar a_{k-1},\bar l_k)>0$ wherever $f(\bar a_{k-1},\bar l_k)>0$. Let

$$
W=\prod_{k=0}^{K}\frac{1}{f(A_k\mid\bar A_{k-1},\bar L_k)} .
$$

Then for every measurable $g$ with $\mathbb E|g(Y^{\bar a})|<\infty$, $\mathbb E[W\,\mathbf 1\{\bar A=\bar a\}\,g(Y)]=\mathbb E[g(Y^{\bar a})]$. Suppose the marginal structural model $\mathbb E[Y^{\bar a}]=m(\bar a;\beta^\ast)$ holds for all $\bar a$ and $\mathbb E|Y^{\bar a}|<\infty$. Then for every bounded $q$,

$$
U_q(\beta)=\mathbb E\big[W\,q(\bar A)\big(Y-m(\bar A;\beta)\big)\big]=\sum_{\bar a}q(\bar a)\big(m(\bar a;\beta^\ast)-m(\bar a;\beta)\big),
$$

so $U_q(\beta^\ast)=0$, and $\beta^\ast$ is identified by $U_q$ exactly when $\beta^\ast$ is the only root of $U_q$; global injectivity of the weighted mean map $\beta\mapsto\sum_{\bar a}q(\bar a)\,m(\bar a;\beta)$ is a sufficient condition (for a linear model $m(\bar a;\beta)=z(\bar a)^\top\beta$ it holds when $\sum_{\bar a}q(\bar a)z(\bar a)^\top$ is nonsingular), while injectivity of the unweighted mean map or pointwise nonsingularity of Jacobians does not suffice. Stabilized weights multiply $W$ by $\prod_kf(A_k\mid\bar A_{k-1})$, a function of $\bar A$ only, which amounts to replacing $q(\bar a)$ by $\tilde q(\bar a)=q(\bar a)\prod_kf(a_k\mid\bar a_{k-1})$: $\beta^\ast$ remains a root, but uniqueness must be checked again for $\tilde q$ (it can fail even when it holds for $q$), and the weighted pseudo-population has treatment-history law $\prod_kf(a_k\mid\bar a_{k-1})$ instead of counting measure.

## Expansion

By induction backwards in time, conditioning on $\bar L_k$ and $\bar A_{k-1}$ and using exchangeability and positivity, each factor $1/f(A_k\mid\cdot)$ replaces the conditional law of the observed treatment at time $k$ by counting measure on the treatment values, and the weighted law of the outcome $Y$, restricted to the event $\bar A=\bar a$ for one history $\bar a$, equals the law of $Y$ under $\mathrm{do}(\bar a)$, which is the g-formula. (The same is not claimed for the covariates $\bar L$.) Over all histories together the mass of the weighted law is their number, not one. A good expansion adds pages for the weighted pseudo-population, the equivalence of IPTW and the g-formula, and stabilized weights.

## Depends on

- [Sequential exchangeability and the g-formula](../../probabilistic-graphical-models/sequential-exchangeability-and-the-g-formula.md)
- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)

## Proof depends on

- [Sequential exchangeability and the g-formula](../../probabilistic-graphical-models/sequential-exchangeability-and-the-g-formula.md)
- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)

## Sources

- J. M. Robins, M. A. Hernan, B. Brumback, *Marginal structural models and causal inference in epidemiology*, Epidemiology 11(5):550-560, 2000. Sections on IPTW estimation and its justification. <https://doi.org/10.1097/00001648-200009000-00011>
