# Clemencon-Lugosi-Vayatis rates for empirical ranking risk minimization

Minimizing the empirical ranking risk, a U-statistic, over a VC class gives excess ranking risk of order $n^{-1/2}$, and faster rates under a low-noise condition.

**Theorem (Clémençon–Lugosi–Vayatis).** Let $(X,Y),(X',Y')$ be i.i.d. on $\mathcal X\times\{-1,1\}$ and let a ranking rule be a measurable $r:\mathcal X\times\mathcal X\to\{-1,1\}$, with ranking risk $L(r)=\mathbb P\big((Y-Y')\,r(X,X')<0\big)$ and minimal risk $L^*$ over all measurable rules. Given $n$ i.i.d. pairs, the empirical risk

$$
L_n(r)=\frac{1}{n(n-1)}\sum_{i\ne j}\mathbf 1\{(Y_i-Y_j)\,r(X_i,X_j)<0\}
$$

is a U-statistic. Let $\mathcal R$ be a class of ranking rules whose class of sets $\{(x,x'):r(x,x')=1\}$ has VC dimension $V<\infty$, and let $r_n\in\arg\min_{\mathcal R}L_n$. Then for some universal constant $c$,

$$
\mathbb E\,L(r_n)-L^*\le\Big(\inf_{\mathcal R}L-L^*\Big)+c\sqrt{V/n}.
$$

If in addition the low-noise condition $\mathbb E_{X'}\big|\eta(x)-\eta(X')\big|^{-\alpha}\le C$ holds for all $x$ (with $\alpha\in[0,1)$, $\eta(x)=\mathbb P(Y=1\mid X=x)$) and $\mathcal R$ contains a Bayes ranking rule, then $\mathbb E\,L(r_n)-L^*\le C'\,(V\log n/n)^{1/(2-\alpha)}$.

## Expansion

Define ranking rules, the ranking risk and its Bayes rule $r^*(x,x')=\operatorname{sign}(\eta(x)-\eta(x'))$. Apply Hoeffding's decomposition of the U-process into an empirical process term and a degenerate U-process term. Bound the first by VC-type Rademacher bounds and the second by moment inequalities for degenerate U-processes, which are of order $V/n$. Under the low-noise condition, derive a variance–excess-risk relation for the projected process and apply a local Rademacher (peeling) argument.

## Depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)

## Proof depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), Sections 2–5. <https://doi.org/10.1214/009052607000000910>
