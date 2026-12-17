# Concentration for variance-weighted empirical suprema

Let $P$ be a probability measure on a measurable space $\mathcal X$, let $n\ge 1$ be an integer, and let $X_1,\ldots,X_n$ be independent with law $P$. For a bounded measurable function $h$, write $Ph=\int h\,dP$, $P_nh=n^{-1}\sum_{i=1}^n h(X_i)$, and $\operatorname{Var}_P(h)=P((h-Ph)^2)$. Let $\mathcal F$ be a nonempty countable class of measurable functions taking values in $[a,b]$, where $a<b$ are real, and let $T:\mathcal F\to[0,\infty)$ satisfy $\operatorname{Var}_P(f)\le T(f)$ for every $f\in\mathcal F$. Fix $r>0$. Use either the maximum weight $w(f)=\max\{r,T(f)\}$ or, for a fixed $\lambda>1$, the geometric weight $w(f)=\min\{r\lambda^k:k\in\{0,1,2,\ldots\},\ r\lambda^k\ge T(f)\}$. Set $\mathcal G=\{(r/w(f))f:f\in\mathcal F\}$ and $V=\sup_{g\in\mathcal G}(Pg-P_ng)$. The centered functions satisfy $|g-Pg|\le b-a$ pointwise and $\operatorname{Var}_P(g)\le r$. For each $x>0$, with probability at least $1-e^{-x}$,

$$
V\le \mathbb E V+\sqrt{\frac{2rx+4(b-a)x\,\mathbb E V}{n}}+\frac{(b-a)x}{3n}.
$$

Here the expectation is over the sample.

## Depends on

None.

## Proof depends on

- [Bousquet's concentration inequality for suprema of empirical processes](bousquet-talagrand-empirical-process-inequality.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, "Local Rademacher complexities", The Annals of Statistics 33(4) (2005), 1497–1537, doi:10.1214/009053605000000282, Section 3.2, proofs of Theorem 3.3, parts 1–2; Appendix A.2, first display in the proof of Theorem 2.1.
