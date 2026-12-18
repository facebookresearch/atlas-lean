# Zhang-Yu convergence and consistency of boosting with early stopping

Greedy boosting with restricted, summably accurate steps drives the empirical convex loss to its infimum over the span of the base class, and boosting stopped where the uniform deviation over the reachable $\ell^1$-ball vanishes is Bayes consistent.

**Theorem (Zhang–Yu).** Let $\mathcal H$ be a symmetric class of base functions with $\sup_{h\in\mathcal H}\|h\|_\infty\le1$, let $\phi(\cdot,y)$ be convex with locally Lipschitz derivative, and let $A(F)=\mathbb E\,\phi(F(X),Y)$ with empirical version $\hat A(F)$ on $n$ i.i.d. samples. Consider greedy boosting $F_0=0$, $F_{k+1}=F_k+\alpha_kh_k$ with $|\alpha_k|\le\epsilon_k$, $\sum_k\epsilon_k=\infty$, $\sum_k\epsilon_k^2<\infty$, and step accuracy $\delta_k\ge0$ with $\sum_k\delta_k<\infty$:

$$
\hat A(F_k+\alpha_kh_k)\le\inf_{|\alpha|\le\epsilon_k,\ h\in\mathcal H}\hat A(F_k+\alpha h)+\delta_k.
$$

Let $s_k=\sum_{j<k}\epsilon_j$, so $F_k$ lies in $s_k\operatorname{conv}(\mathcal H)$; let $L_\phi(s)$ and $M_\phi(s)$ be the Lipschitz constant and the supremum of $\phi(\cdot,y)$ on $[-s,s]$ (uniformly in $y$), and $R_n(\mathcal H)$ the Rademacher complexity of $\mathcal H$.

1. (numerical convergence) For every $\bar F$ in the span of $\mathcal H$, $\hat A(F_k)\le\hat A(\bar F)+e_k(\bar F)$, where $e_k(\bar F)\to0$ as $k\to\infty$ and $e_k(\bar F)$ depends only on the $\ell^1$-norm of $\bar F$, on $(\epsilon_j)$, $(\delta_j)$ and on the local smoothness of $\phi$ (not on the sample). In particular $\limsup_k(\hat A(F_k)-\hat A(\bar F))\le0$; the comparison is one-sided.
2. (consistency) Suppose $\inf_{F\in\operatorname{span}\mathcal H}A(F)=\inf_FA(F)$, and the stopping times $k_n\to\infty$ satisfy

$$
L_\phi(s_{k_n})\,s_{k_n}\,R_n(\mathcal H)\to0\qquad\text{and}\qquad\frac{M_\phi(s_{k_n})}{\sqrt n}\to0.
$$

Then $A(F_{k_n})\to\inf_FA(F)$ in probability; for classification-calibrated $\phi$ this gives $L(\operatorname{sign}F_{k_n})\to L^*$.

## Expansion

Analyze one boosting step as approximate coordinate descent, bounding the decrease of $\hat A$ through local smoothness of $\phi$, the step restriction and the slack $\delta_k$; summing against a comparator $\bar F$ gives the sample-free bound $e_k(\bar F)$. For part 2, the two displayed conditions make $\sup_{F\in s_{k_n}\operatorname{conv}\mathcal H}|\hat A(F)-A(F)|\to0$ in probability, by symmetrization and the contraction inequality (the term $2L_\phi(s)sR_n(\mathcal H)$) plus bounded differences (the term $M_\phi(s)\sqrt{2\log(1/\delta)/n}$). Then for any fixed $\bar F$ in the span, $A(F_{k_n})\le\hat A(F_{k_n})+o_p(1)\le\hat A(\bar F)+e_{k_n}(\bar F)+o_p(1)\le A(\bar F)+o_p(1)$; take $\bar F$ with $A(\bar F)$ close to the infimum.

## Depends on

- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Proof depends on

- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Sources

- T. Zhang and B. Yu, *Boosting with early stopping: convergence and consistency*, Annals of Statistics 33(4) (2005), Sections 3–4. <https://doi.org/10.1214/009053605000000255>
