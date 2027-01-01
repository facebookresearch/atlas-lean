# Clemencon-Lugosi-Vayatis rates for empirical ranking risk minimization

Minimizing the empirical ranking risk, a U-statistic, over a countable class of VC dimension $V$ gives expected ranking risk above the best in the class of order $O(\sqrt{V/n})$. If the class contains a Bayes ranking rule, then for fixed $V$ and $0 < \alpha < 1$ the inverse-gap condition below gives a faster rate for the excess over the Bayes risk.

**Theorem (Clémençon–Lugosi–Vayatis).** Let $(X,Y),(X',Y')$ be i.i.d. on $\mathcal X\times\{-1,1\}$ and let a ranking rule be a measurable $r:\mathcal X\times\mathcal X\to\{-1,1\}$, with ranking risk $L(r)=\mathbb P\big((Y-Y')\,r(X,X')<0\big)$ and minimal risk $L^*$ over all measurable rules. Given $n\ge2$ i.i.d. pairs, the empirical risk

$$
L_n(r)=\frac{1}{n(n-1)}\sum_{i\ne j}\mathbf 1\{(Y_i-Y_j)\,r(X_i,X_j)<0\}
$$

is a U-statistic. Let $\mathcal R$ be a nonempty countable class of ranking rules whose class of sets $\{(x,x'):r(x,x')=1\}$ has VC dimension $V<\infty$, and let $r_n\in\arg\min_{\mathcal R}L_n$ be chosen as a measurable function of the sample. Then for some universal constant $c$,

$$
\mathbb E\,L(r_n)-L^*\le\Big(\inf_{\mathcal R}L-L^*\Big)+c\sqrt{V/n}.
$$

If in addition the low-noise condition $\mathbb E_{X'}\big|\eta(x)-\eta(X')\big|^{-\alpha}\le C$ holds for all $x$ (with $\alpha\in[0,1)$, $\eta(x)=\mathbb P(Y=1\mid X=x)$) and $\mathcal R$ contains a Bayes ranking rule, then $\mathbb E\,L(r_n)-L^*\le C'\,(V\log n/n)^{1/(2-\alpha)}$.

## Expansion


For the first-order rate, reduce the mean estimation error to a Rademacher average over disjoint pairs. For the fast rate, decompose the empirical excess risk into its first projection and a degenerate remainder. In the tie-free scoring case the inverse-gap condition bounds the projection variance, and the VC tail bound turns this variance control into a fast-rate estimate. The remaining steps are to detail the pairing and first-order VC estimates, prove the uniform bound on the degenerate remainder and the localized empirical-process estimate, account for ties and the passage from general rules to symmetric kernels, and derive the expected fast rate from the tail bound.

## Depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)

## Proof depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Disjoint-pair Rademacher bound for ranking empirical risk minimization](disjoint-pair-rademacher-bound-for-ranking-erm.md)
- [Hoeffding decomposition of empirical excess ranking risk](hoeffding-decomposition-of-empirical-excess-ranking-risk.md)
- [Inverse score-gap moments bound the bipartite ranking projection variance](inverse-score-gap-moments-bound-ranking-projection-variance.md)
- [A projected-variance VC tail bound for ranking empirical risk minimization](projected-variance-vc-tail-bound-for-ranking-erm.md)

## Sources

- S. Clémençon, G. Lugosi and N. Vayatis, *Ranking and empirical minimization of U-statistics*, Annals of Statistics 36(2) (2008), Sections 2–5. <https://doi.org/10.1214/009052607000000910>
