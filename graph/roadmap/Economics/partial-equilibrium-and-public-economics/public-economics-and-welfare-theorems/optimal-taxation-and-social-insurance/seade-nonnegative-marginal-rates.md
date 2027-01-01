# Seade nonnegativity of optimal marginal income tax rates

Under agent monotonicity with consumption and leisure both normal, and a social marginal value of consumption that strictly declines with skill, a regular redistributive optimal nonlinear income tax never subsidizes earnings at the margin: marginal rates are nonnegative everywhere and strictly positive between the endpoints.

**Setting.** Use the continuum-of-skills problem of the zero-top-rate theorem: skills in $[\underline n,\bar n]$ with $0<\underline n<\bar n<\infty$, density $f>0$, utility $V(c,y;n)=U(c,y/n)$, welfare $\int G(V)f\,dn$ with $G$ differentiable, strictly increasing and concave, resource constraint $\int(y-c)f\,dn\ge R$, and marginal rate $\tau(n)=1+V_y/V_c$. Assume agent monotonicity, that is $M=-V_y/V_c$ strictly decreasing in $n$ at every $(c,y)$ with $y>0$, in the form $M_n<0$, and that consumption and leisure are both normal goods for $U$.

**Theorem (Seade 1982).** Let $(c,y)$ be an optimum with $c,y>0$ and with $y$ continuous, piecewise continuously differentiable and strictly increasing on $[\underline n,\bar n]$. Suppose that it is regular: the multiplier $\lambda$ on resources is positive, the utilities of the two endpoint types are free, and the first-order conditions of the control problem hold up to the endpoints, with continuous coefficients in the costate equation. Suppose also that the social marginal value of consumption $b(n)=G'(V)\,V_c$, taken at $(c(n),y(n);n)$, is strictly decreasing in $n$. Then

$$
\tau(n)\ge0\quad\text{for all }n\in[\underline n,\bar n],\qquad \tau(n)>0\quad\text{for all }n\in(\underline n,\bar n).
$$

Normality in the weak sense does not give the strict decline of $b$, and without this decline the strict sign can fail. For $U(c,L)=c-L-L^2/2$, where extra income leaves leisure unchanged, $G(V)=V$, $R=0$ and $n$ uniform on $[2,3]$, the allocation $c=y=n(n-1)$ is optimal and has $\tau(n)=0$ for all $n$.

## Expansion

- Take utility $v(n)=V(c(n),y(n);n)$ as the state and write consumption as $C(v,y,n)$. Then $v'=H(v,y,n)$ with $H=V_n(C(v,y,n),y;n)$, $C_y=M$ and $H_y=-V_cM_n>0$, and the condition for $y$ is $\lambda f\tau=-\mu H_y$ with the costate $\mu$.
- Write the first-order condition expressing $\tau(n)/(1-\tau(n))$ as a positive factor times the costate $-\mu(n)$, with $\mu(\underline n)=\mu(\bar n)=0$.
- Compare $b$ with the resource multiplier, which averages it: the costate equation $\mu'+H_v\mu=f(\lambda-b)/V_c$ with $\mu(\underline n)=\mu(\bar n)=0$ and $A(n)=\exp\int_{\underline n}^nH_v$ gives $\lambda=\int Afb/V_c\,dn\,\big/\int Af/V_c\,dn$.
- Show $\mu<0$ on the open interval: as $b$ strictly decreases, $A\mu=\int_{\underline n}^nAf(\lambda-b)/V_c$ first falls from zero and then rises back to it, so $\mu$ cannot change sign.
- Derive the strict decline of $b$, or the sign of $\mu$ directly, from the exact hypotheses of Seade's paper, with concavity of $G$ and normality in the strict form that is needed. Weak normality or quasiconcavity of $U$ alone is not enough.
- Translate the sign of $\mu$ into the sign of $\tau$.

## Depends on

- [Sadka-Seade zero marginal tax at the top](sadka-seade-zero-top-marginal-rate.md)

## Proof depends on

- [Sadka-Seade zero marginal tax at the top](sadka-seade-zero-top-marginal-rate.md)

## Sources

- Seade (1982), On the sign of the optimum marginal income tax, Review of Economic Studies: [doi:10.2307/2297292](https://doi.org/10.2307/2297292)
