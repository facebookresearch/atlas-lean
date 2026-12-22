# Costly state verification contract

A borrower holds a project whose return $x$ is a random variable with values in an interval $X=[\underline{x},\overline{x}]$ and a positive density on $X$. The borrower observes $x$ privately; the lender can observe it only by paying a verification cost $c>0$, which the lender bears. After the return is realized the borrower announces a state $\hat{x}\in X$. A deterministic contract is a pair $(S,R)$ consisting of a measurable verification set $S\subseteq X$, on which announcements are verified, and a measurable repayment function $R\colon X\to\mathbb{R}$ that satisfies limited liability,

$$
R(x)\le x\qquad\text{for every }x\in X.
$$

If $\hat{x}\in S$ the state is verified and the borrower pays $R(x)$ at the verified true state $x$; if $\hat{x}\notin S$ the borrower pays $R(\hat{x})$. The lender is risk neutral. The borrower has a strictly increasing concave utility $u\colon\mathbb{R}\to\mathbb{R}$ of the residual return, the realized return minus the payment, and is risk neutral if $u$ is affine. A contract is incentive compatible if, in every state $x\in X$, the truthful announcement $\hat{x}=x$ maximizes the borrower's utility among all announcements $\hat{x}\in X$. Given the lender's required expected return $K\in\mathbb{R}$, the contracting program chooses an incentive-compatible contract to maximize the borrower's expected utility $\mathbb{E}[u(x-R(x))]$ subject to the lender's participation constraint

$$
\mathbb{E}\bigl[R(x)-c\,\mathbf{1}_S(x)\bigr]\ge K.
$$

The standard debt contract with face value $D\in\mathbb{R}$ has verification set $S=\{x\in X:x\lt D\}$ and repayment $R(x)=\min(x,D)$: the borrower repays $D$ when able, and in the default states $x\lt D$ the return is verified and seized. Its expected net return to the lender is

$$
g(D)=\mathbb{E}\bigl[\min(x,D)\bigr]-c\,P(x\lt D),\qquad D\in\mathbb{R}.
$$

The function $g$ is continuous because $x$ has a density, and it equals $D$ for $D\le\underline{x}$ and $\mathbb{E}[x]-c$ for $D\ge\overline{x}$, so its maximum over $\mathbb{R}$ is attained on $[\underline{x},\overline{x}]$.

## Sources

- Robert M. Townsend, "Optimal contracts and competitive markets with costly state verification", *Journal of Economic Theory* 21(2):265–293, 1979, [doi:10.1016/0022-0531(79)90031-0](https://doi.org/10.1016/0022-0531(79)90031-0).
- Douglas Gale and Martin Hellwig, "Incentive-compatible debt contracts: the one-period problem", *The Review of Economic Studies* 52(4):647–663, 1985, [doi:10.2307/2297737](https://doi.org/10.2307/2297737).
