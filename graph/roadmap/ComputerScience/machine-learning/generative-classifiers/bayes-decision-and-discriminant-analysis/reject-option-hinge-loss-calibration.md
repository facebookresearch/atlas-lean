# Calibration of the generalized hinge loss for classification with a reject option

For thresholds strictly between zero and one, the generalized hinge risk and the risk with rejection share a ternary minimizer. At threshold $1/2$ a linear bound relates their excess risks.

**Theorem (Bartlett–Wegkamp).** Let $(X,Y)\in\mathcal X\times\{-1,1\}$ with $\eta(x)=\mathbb P(Y=1\mid X=x)$, and fix a rejection cost $d\in(0,1/2)$. For a real-valued $f$ and a threshold $\delta>0$, the decision rule rejects when $|f(x)|\le\delta$ and otherwise predicts $\operatorname{sign} f(x)$, with cost $d$ for rejection and $1$ for an error; let $L_d(f)$ be its risk and $L_d^*$ the minimal risk over all measurable rules. Let $a=(1-d)/d$ and

$$
\phi_d(z)=\begin{cases}1-az & z<0,\\ 1-z & 0\le z<1,\\ 0 & z\ge1.\end{cases}
$$

1. The conditional risk $C_\eta(z)=\eta\phi_d(z)+(1-\eta)\phi_d(-z)$ has a minimizer $z^*(\eta)\in\{-1,0,1\}$: $z^*=-1$ if $\eta<d$, $z^*=0$ if $d<\eta<1-d$, $z^*=1$ if $\eta>1-d$; at $\eta=d$ (resp. $\eta=1-d$) every point of $[-1,0]$ (resp. $[0,1]$) is a minimizer, and at $\eta=0$ (resp. $\eta=1$) every $z\le-1$ (resp. $z\ge1$) is. For the ternary selector $f^*(x)=z^*(\eta(x))$ use $z^*(d)=-1$ and $z^*(1-d)=1$ to match Chow's posterior threshold rule. With $0<\delta<1$ this selector rejects exactly when $d<\eta(x)<1-d$. Bartlett and Wegkamp's selector in (2) takes $0$ at both boundaries instead.
2. For every measurable $f$, the rule with $\delta=1/2$ satisfies

$$
L_d(f)-L_d^*\le C_d\big(R_{\phi_d}(f)-R_{\phi_d}^*\big),
$$

where $R_{\phi_d}(f)=\mathbb E\,\phi_d(Yf(X))$, $R_{\phi_d}^*$ is its infimum and $C_d<\infty$ depends only on $d$. Hence $\phi_d$-consistent procedures are consistent for the reject problem.

## Expansion

Compute $C_\eta(z)$ on the four linear pieces determined by $z\in\{-1,0,1\}$ and identify its minimizer sets as functions of $\eta$, including the flat pieces at $\eta\in\{d,1-d\}$ and the half-lines at $\eta\in\{0,1\}$. Compare the conditional excess $\phi_d$-risk at any $z$ with the conditional excess Chow cost of the thresholded decision, case by case, to obtain a linear comparison with constant $C_d$. Integrate over $X$.

## Depends on

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)

## Proof depends on

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)
- [Chow's rule minimizes the penalized risk](chow-rule-minimizes-risk.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, p. 1824, (1)–(2) for the risk and their selector; §2, pp. 1825–1827, Proposition 1 and its proof for the conditional loss, Theorem 2 and Remark 3 for the excess-risk bound.
- Acceptance at equality: H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §3.1, p. 4, (6).
