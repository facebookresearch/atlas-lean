# Taskar-Guestrin-Koller: generalization bound for max-margin Markov networks

For max-margin Markov networks on pairwise structures with per-label Hamming loss, the expected loss is bounded by the empirical margin loss plus a complexity term that grows only logarithmically in the number of labels.

**Theorem (Taskar–Guestrin–Koller).** Consider structured outputs $y=(y_1,\dots,y_l)$, each label taking $k$ values, on a pairwise Markov network with edge set $E$, scores $w^\top f_x(y)$ with $f_x(y)=\sum_{(i,j)\in E}f_x(y_i,y_j)$, and predictions $\arg\max_yw^\top f_x(y)$. Let $t_x$ be the true labelling of $x$, $\Delta t_x(y)$ the number of labels on which $y$ differs from $t_x$, and $L(w,x)=\frac1l\Delta t_x(\arg\max_yw^\top f_x(y))$ the per-label loss. For $\gamma>0$, the $\gamma$-margin per-label loss is

$$
L_\gamma(w,x)=\sup_{z:\,|z(y)-w^\top f_x(y)|\le\gamma\,\Delta t_x(y)\ \forall y}\ \frac1l\,\Delta t_x\Big(\arg\max_yz(y)\Big).
$$

Assume $l,k\ge1$, a nonempty edge set $E$ of unordered pairs, ties in $\arg\max$ broken by a fixed deterministic rule, and edge features bounded uniformly in $x$: $\sup_x\max_{\{i,j\}\in E,\,y_i,y_j}\|f_x(y_i,y_j)\|_2\le R_{\mathrm{edge}}$. Let $q=\max_i|\{e\in E:i\in e\}|\ge1$ be the maximum number of edges incident to a label. Then for every $\delta\in(0,1)$ there is a constant $K$ such that, for every fixed $\gamma>0$ and sample size $m>1$, with probability at least $1-\delta$ over $m$ i.i.d. samples, simultaneously for all $w$,

$$
\mathbb E_xL(w,x)\le\hat{\mathbb E}_SL_\gamma(w,x)+\sqrt{\frac Km\Big[\frac{R_{\mathrm{edge}}^2\|w\|_2^2q^2}{\gamma^2}\big(\ln m+\ln l+\ln q+\ln k\big)+\ln\frac1\delta\Big]} .
$$

## Expansion

The proof uses a covering-number argument for margin classifiers: a cover of the loss class is built from covers of the individual edge feature differences $\Delta f_x(y_i,y_j)$, and a union bound over the finite cover combined with Hoeffding's inequality gives the uniform deviation. The cover has size polynomial in the number of edges rather than in the number of joint labellings, which yields the logarithmic dependence on $l$ and the dependence only on the per-edge radius $R_{\mathrm{edge}}$. Chain-structured models and Viterbi decoding are a special case of the setting, not ingredients of the proof. A good expansion adds pages for the per-label margin loss, covering numbers of linear function classes and the edge-wise cover construction.

## Depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [The uniform-deviation event and the union bound event](../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/finite-class-learning-bounds/set-of-lt-sup-deviation-subset.md)

## Sources

- B. Taskar, C. Guestrin, D. Koller, *Max-margin Markov networks*, Advances in Neural Information Processing Systems 16 (NIPS 2003), official proceedings, 2004. Section 6, the per-label margin loss and Theorem 6.1. [https://proceedings.neurips.cc/paper_files/paper/2003/file/878d5691c824ee2aaf770f7d36c151d6-Paper.pdf](https://proceedings.neurips.cc/paper_files/paper/2003/file/878d5691c824ee2aaf770f7d36c151d6-Paper.pdf)
