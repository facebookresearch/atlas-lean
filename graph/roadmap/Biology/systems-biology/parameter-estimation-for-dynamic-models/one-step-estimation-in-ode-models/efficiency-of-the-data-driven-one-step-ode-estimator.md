# Efficiency of the data-driven one-step ODE estimator

**Setting.** Let $d \ge 1$, $p \ge 0$ and $T > 0$. Let $H \subset \mathbb R^{d+p}$ be a compact parameter set contained in an open set $U$, and for every full parameter $\eta=(\xi,\theta) \in U$ let $x(\eta,t)\in\mathbb R^d$ solve the ODE system $\dot x=F(x;\theta)$, $x(0)=\xi$, on $[0,T]$. With a true parameter $\eta_0 \in H$, observation times $t_j$ and measurement errors $\epsilon_{ij}$, observe

$$Y_{ij}=x_i(\eta_0,t_j)+\epsilon_{ij},\qquad i=1,\dots,d,\ j=1,\dots,n .$$

Let $x'_\eta(\eta,t)$ be the $d\times(d+p)$ Jacobian of the solution with respect to $\eta$ and define the least-squares score

$$\Psi_n(\eta)=\sum_{j=1}^n x'_\eta(\eta,t_j)^{\top}\big(Y_j-x(\eta,t_j)\big).$$

Given a preliminary estimator $\hat\eta_n$ (for instance a smooth-and-match or integral estimator that avoids numerical integration), *Le Cam's one-step estimator* is a single Newton step on $\Psi_n$,

$$\bar\eta_n=\hat\eta_n-A^{-1}\Psi_n(\hat\eta_n),\qquad A=\tfrac{d}{d\eta}\Psi_n(\hat\eta_n),$$

and its *Gauss–Newton* variant takes instead $A=-\sum_j x'_\eta(\hat\eta_n,t_j)^{\top}x'_\eta(\hat\eta_n,t_j)$, which avoids second derivatives of the solution; when $A$ is singular, $A^{-1}$ is taken to be $0$. For a grid $\rho_n(1),\dots,\rho_n(N)$ of $N \ge 1$ smoothing parameters, the *data-driven* version $\bar\eta_n^{*}$ picks, among the $N$ one-step estimators started from $\hat\eta_{\rho_n(k)}$, one with the smallest residual sum of squares $\sum_j\|Y_j-x(\eta,t_j)\|^2$, ties broken by any measurable choice.

**Theorem 1 (asymptotic efficiency).** Assume: the $t_j$ are i.i.d. with distribution $F_T$ supported on $[0,T]$; the $\epsilon_{ij}$ are i.i.d. with mean $0$, finite second moment and variance $\sigma^2>0$, independent of the $t_j$; for every $t \in [0,T]$ the map $\eta \mapsto x(\eta,t)$ is three times continuously differentiable on $U$, and its partial derivatives in $\eta$ through order three are continuous in $(\eta,t)$ on $U \times [0,T]$; the information matrix

$$I(\eta)=\frac1{\sigma^2}\sum_{i=1}^d\int_0^T\Big(\tfrac{d}{d\eta}x_i(\eta,t)\Big)^{\top}\Big(\tfrac{d}{d\eta}x_i(\eta,t)\Big)\,dF_T(t)$$

is nonsingular at $\eta_0$; the preliminary estimators and the one-step estimators are measurable; and every deterministic choice $\rho_n$ in the grid gives a $\sqrt n$-consistent preliminary estimator, that is, $\sqrt n\,(\hat\eta_{\rho_n}-\eta_0)$ is bounded in probability. Then, for the Newton step and for the Gauss–Newton step alike,

$$\sqrt n\,(\bar\eta_n^{*}-\eta_0)\xrightarrow{d}\mathcal N\big(0,\ I(\eta_0)^{-1}\big).$$

## Proof sketch

A Taylor expansion of $\Psi_n$ around $\eta_0$ shows that one Newton step from a $\sqrt n$-consistent start removes the first-order error: $\sqrt n(\bar\eta_n-\eta_0)=-(\tfrac1n\tfrac{d}{d\eta}\Psi_n)^{-1}\tfrac1{\sqrt n}\Psi_n(\eta_0)+o_P(1)$, and $\tfrac1n\tfrac{d}{d\eta}\Psi_n\to-\sigma^2 I(\eta_0)$ while $\tfrac1{\sqrt n}\Psi_n(\eta_0)\to\mathcal N(0,\sigma^4I(\eta_0))$. Since each of the finitely many candidates is asymptotically equivalent to the least-squares estimator, so is the residual-minimizing selection.

## Remarks

The source's claims beyond the statement above. Dattner and Gugushvili compare the limit with that of the least-squares estimator: "Under conditions of Theorem 1, the limit covariance matrix in Equation 13 coincides with the limit covariance matrix of the least squares estimator; compare with Example 5.27 in van der Vaart (1998)." (Remark 2). On the computation of the one-step estimator, with step (ii) the evaluation of $\Psi_n(\hat\eta_n)$ and of its derivative matrix: "step (ii) reduces to requiring just one numerical integration of the sensitivity and variational equations associated with the system (Equation (1))" (Section 2, "One-step estimate for ordinary differential equations").

## Sources

- Dattner I, Gugushvili S, "Application of one-step method to parameter estimation in ODE models", Statistica Neerlandica (2018), Section 2, Equations (4)-(13), Theorem 1 and Remarks 2 and 4, <https://doi.org/10.1111/stan.12124>, PMCID PMC5993282.
