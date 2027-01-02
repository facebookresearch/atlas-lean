# Finite-class empirical reward maximization

**Lemma.** Let $K\ge1$ and $n\ge1$ be integers. On a nonempty measurable context space $\mathcal X$, let $\mathcal H$ be a class of $m\ge2$ distinct measurable policies into the discrete set $\{1,\ldots,K\}$. Draw $n$ independent observations $(X_i,A_i,r_{i,A_i})$, $i=1,\ldots,n$, by uniform exploration: the pairs $(X_i,\mathbf r_i)$ are i.i.d. in $\mathcal X\times[0,1]^K$, and the arms $A_i$ are independent uniform draws, independent of all pairs. For each $h\in\mathcal H$ set

$$
\widehat R_n(h)=\frac{1}{n}\sum_{i=1}^n K r_{i,A_i}\mathbf 1_{\{A_i=h(X_i)\}},\qquad R(h)=\mathbb E[r_{i,h(X_i)}].
$$

Let $\widehat h_n$ maximize $\widehat R_n$ over $\mathcal H$, with ties resolved by a fixed order. There is a universal constant $C>0$ such that the expected excess reward of the best policy over $\widehat h_n$ obeys

$$
\mathbb E\left[\max_{h\in\mathcal H}R(h)-R(\widehat h_n)\right]\le C\sqrt{\frac{K\ln m}{n}}.
$$

**Proof outline.** Write $M_n=\max_{h\in\mathcal H}|\widehat R_n(h)-R(h)|$ and $b=\ln(2m)$. The exploration score has mean $R(h)$, is in $[0,K]$, and has variance at most $K$. Two-sided Bernstein and a union bound give, for all real $u\ge0$,

$$
\Pr\left(M_n>\sqrt{\frac{2K(b+u)}{n}}+\frac{2K(b+u)}{3n}\right)\le e^{-u}.
$$

If $f(u)$ denotes the threshold in this display and $U$ has a rate-one exponential law, this tail bound implies $\mathbb E[M_n]\le\mathbb E[f(U)]\le f(1)$, the last step by concavity. Comparing a true maximizer with $\widehat h_n$ and using empirical optimality bounds the reward gap by $2M_n$. It is also at most one. Since $b+1\le4\ln m$, if $K\ln m/n\le1$ both terms of $2f(1)$ are bounded by a universal constant times $\sqrt{K\ln m/n}$. If $K\ln m/n>1$, use the unit bound instead.

## Depends on

- [Uniform exploration reward estimator](epoch-greedy-uniform-reward-estimator.md) — scores averaged by the empirical objective.

## Proof depends on

- [Uniform exploration reward estimator](epoch-greedy-uniform-reward-estimator.md) — unbiasedness, range, and second moment for Bernstein's inequality.

## Sources

- J. Langford and T. Zhang, *The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*, NeurIPS 2007, Definition 3.1 (PDF p. 4) and the finite-class Bernstein argument in Section 4.1 (PDF p. 6). [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf)
