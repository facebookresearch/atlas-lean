# Equivalent (local/sigma-) martingale measure

A probability measure with the same null sets as the reference measure under which discounted asset prices have no drift: they are martingales, local martingales or sigma-martingales. Such a measure prices a claim by expectation when the discounted value of the claim is a true martingale under it. The existence of an equivalent sigma-martingale measure is equivalent to [no free lunch with vanishing risk](no-free-lunch-with-vanishing-risk.md), which is stronger than absence of arbitrage alone.

**Setting.** Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ be a filtered probability space satisfying the usual conditions, with finite horizon $T>0$. Let $S=(S^1,\dots,S^d)$ be an $\mathbb{R}^d$-valued semimartingale of asset prices expressed in units of a strictly positive numeraire, so the numeraire has constant price $1$.

**Definition (Equivalent martingale measures).** A probability measure $Q$ on $\mathcal{F}_T$ is equivalent to $P$, written $Q\sim P$, if $Q(A)=0$ exactly when $P(A)=0$ for $A\in\mathcal{F}_T$; equivalently $Z_T=dQ/dP$ satisfies $Z_T>0$ almost surely and $E_P[Z_T]=1$. Such a $Q$ is

- an equivalent martingale measure if every $S^i$ is a $Q$-martingale, that is $E_Q[|S^i_t|]<\infty$ and $E_Q[S^i_t\mid\mathcal{F}_s]=S^i_s$ for $0\le s\le t\le T$;
- an equivalent local martingale measure if every $S^i$ is a $Q$-local martingale;
- an equivalent sigma-martingale measure if $S$ is a $Q$-sigma-martingale.

Here $S$ is a $Q$-sigma-martingale if there are an $\mathbb{R}^d$-valued $Q$-martingale $M$ and a predictable process $\varphi$ with values in $(0,\infty)$ such that

$$
S_t=S_0+\int_0^t\varphi_u^{-1}\,dM_u,\qquad 0\le t\le T.
$$

Write $\mathcal{M}^e(S)\subseteq\mathcal{M}^e_{\mathrm{loc}}(S)\subseteq\mathcal{M}^e_{\sigma}(S)$ for the three sets.

**Conventions.** A locally bounded sigma-martingale is a local martingale, and a bounded local martingale is a martingale, so the three sets coincide for bounded $S$. The definition depends on $P$ only through its null sets, and a change of numeraire changes the sets by the corresponding density process when the ratio of the new to the old numeraire starts at a positive deterministic constant and, divided by this constant, is a true martingale under the measure one starts from. A random initial ratio can destroy integrability: in the new units the old numeraire has the reciprocal of the ratio as its price, which need not have a finite mean even if the ratio is bounded and constant in time.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Harrison and Pliska, Martingales and stochastic integrals in the theory of continuous trading (1981)](https://doi.org/10.1016/0304-4149(81)90026-0)
- [Delbaen and Schachermayer, The fundamental theorem of asset pricing for unbounded stochastic processes (1998)](https://doi.org/10.1007/s002080050220)
