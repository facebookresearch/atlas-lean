# Gordon zero source-based capital tax in a small open economy

A small open economy facing a fixed world return should not tax capital at source if its labor supply responds continuously to transfers: any such tax is borne by immobile labor through lower wages, and an equivalent wage tax raises strictly more revenue at the same private allocation.

**Setting.** Use the small open economy case of the system of jurisdictions with mobile capital, with world return $r>0$. Output is $F(K,L)=Lf(K/L)$ with $f$ continuous on $[0,\infty)$ and twice continuously differentiable on $(0,\infty)$, $f^{\prime}>0$, $f^{\prime\prime}<0$, satisfying the Inada conditions. For a gross cost of capital $\rho>0$ let $k(\rho)$ solve $f^{\prime}(k)=\rho$ and $w(\rho)=f(k(\rho))-\rho k(\rho)>0$. A policy is a source tax $t>-r$ and a wage tax $\tau<1$; firms set $K=k(r+t)L$ and pay wage $w(r+t)$. Residents own assets $a$ earning $r$, receive a lump-sum transfer $b\ge0$, and choose labor $L\ge0$ to maximize a utility $u(c,L)$ strictly increasing in $c$, with $c=(1-\tau)w(r+t)L+ra+b$. Revenue is $tK+\tau w(r+t)L-b$.

**Theorem (Gordon 1986).** Let $(t,\tau)$ with $t\ne0$ and $b=0$ induce labor supply $L>0$. Define $\tau^{\prime}$ by

$$
(1-\tau^{\prime})\,w(r)=(1-\tau)\,w(r+t).
$$

Then $(0,\tau^{\prime})$ leaves the net wage and with it the set of optimal labor choices unchanged. If the same $L$ is chosen, consumption is unchanged too and revenue rises by

$$
L\Big(\int_r^{r+t}k(\rho)\,d\rho-t\,k(r+t)\Big)>0 .
$$

Returning a sufficiently small positive part of this surplus as a lump-sum transfer makes the old labor choice with strictly higher consumption available, so utility rises strictly. Suppose that the labor supply chosen under $(0,\tau^{\prime})$ and a transfer $b$ varies continuously with $b$ at $b=0$, starting there from the same $L$ as in the comparison of revenues. Then revenue stays above its old level for small $b>0$. Thus, under this condition, no policy with $t\ne0$ and $b=0$ that induces positive labor can be optimal. Without it the conclusion can fail, because even a small transfer can make labor supply jump to a much lower level, and the tax base with it. No strict conclusion is made when labor is zero.

## Depends on

- [System of jurisdictions with mobile capital and local public goods](jurisdiction-system-with-mobile-capital.md)

## Proof depends on

- [System of jurisdictions with mobile capital and local public goods](jurisdiction-system-with-mobile-capital.md)

## Sources

- Gordon (1986), Taxation of investment and savings in a world economy, American Economic Review 76(5), 1086-1102. Working-paper record of the same analysis: [Taxation of Investment and Savings in a World Economy: The Certainty Case, NBER Working Paper 1723 (1985)](https://doi.org/10.3386/w1723)
