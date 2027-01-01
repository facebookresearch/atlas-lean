# Jensen-Meckling agency cost of outside equity and asset substitution

An owner-manager who sells outside equity bears only part of the cost of perquisites and so may consume more of them, weakly lowering firm value; with risky debt outstanding, a mean-preserving spread of firm value can only weakly raise the value of equity and weakly lower the value of debt.

**Setting (perquisites).** Firm value without perquisites is $V_0>0$. A manager owning fraction $\alpha\in(0,1]$ of the equity chooses perquisite spending $F\in[0,V_0]$, which costs the firm $F$ and gives her utility $u(F)$, where $u$ is continuously differentiable, strictly increasing and strictly concave. She maximizes $\alpha(V_0-F)+u(F)$; let $F^*(\alpha)$ be the maximizer.

**Setting (asset substitution).** Terminal firm value is a nonnegative integrable random variable $V$; debt with face value $D>0$ is repaid $\min(V,D)$ and equity receives $\max(V-D,0)$; values are expectations under a fixed pricing measure.

**Theorem (Jensen and Meckling 1976).**

1. $F^*(\alpha)$ is nonincreasing in $\alpha$, strictly decreasing wherever it is interior, so firm value $V_0-F^*(\alpha)$ is nondecreasing in the manager's share and nonincreasing as outside equity $1-\alpha$ grows, strictly wherever $F^*(\alpha)$ is interior.
2. If outside buyers anticipate $F^*(\alpha)$, the owner-manager bears the full reduction $F^*(\alpha)-F^*(1)$ in firm value relative to sole ownership.
3. If $V'$ is a mean-preserving spread of $V$, then $E[\max(V'-D,0)]\ge E[\max(V-D,0)]$ and $E[\min(V',D)]\le E[\min(V,D)]$: asset substitution can only weakly raise the value of equity and weakly lower the value of debt. Both stay the same when the spread keeps every value of $V$ on its side of $D$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [M. C. Jensen, W. H. Meckling, Theory of the firm: Managerial behavior, agency costs and ownership structure, Journal of Financial Economics 3 (1976) 305–360](https://doi.org/10.1016/0304-405x(76)90026-x)
