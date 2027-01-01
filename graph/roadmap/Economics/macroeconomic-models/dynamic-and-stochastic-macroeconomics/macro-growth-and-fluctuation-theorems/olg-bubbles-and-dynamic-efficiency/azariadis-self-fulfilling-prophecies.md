# Azariadis self-fulfilling prophecies

In the monetary overlapping-generations economy, prices can depend on a purely extrinsic sunspot in rational-expectations equilibrium; near the monetary steady state this happens exactly when the offer curve bends backward strongly enough.

**Setting.** Use the monetary example of the [Stationary sunspot equilibrium](stationary-sunspot-equilibrium.md) page with endowment $(e_1,e_2)$, $e_1>0$, $e_2\ge0$, $C^2$ utilities $u,v$ with $u',v'>0$ and $u'',v''<0$, money stock $M>0$ and a two-state chain with matrix $\Pi$. Write $A(m)=m\,u'(e_1-m)$ and $B(m)=m\,v'(e_2+m)$, so equilibrium requires $A(m(i))=\sum_j\pi_{ij}B(m(j))$. Assume the Samuelson inequality $u'(e_1)<v'(e_2)$ and the opposite strict inequality $\lim_{c\downarrow0}u'(c)>v'(e_2+e_1)$ at the other endpoint. Then there is a unique interior monetary steady state $m^*\in(0,e_1)$ solving $u'(e_1-m^*)=v'(e_2+m^*)$. Since $A'(m^*)>0$, the slope of the perfect-foresight map $m_t\mapsto m_{t+1}$ at $m^*$ is $\lambda=A'(m^*)/B'(m^*)$ when $B'(m^*)\ne0$.

**Theorem (Azariadis 1981).**

1. If $B'(m^*)<-A'(m^*)$, i.e. the offer curve is backward bending at $m^*$ with $\lambda\in(-1,0)$, then there exist two-state matrices $\Pi$ and stationary sunspot equilibria with $m(1)\ne m(2)$ arbitrarily close to $m^*$.
2. If $B'(m^*)\ge0$, or more generally if $|\lambda|>1$, no two-state stationary sunspot equilibrium lies in a sufficiently small neighbourhood of $(m^*,m^*)$.

## Expansion

- Let $\mu=1-\pi_{12}-\pi_{21}\in[-1,1]$, the second eigenvalue of $\Pi$. Subtracting the two equilibrium conditions gives $A(m(1))-A(m(2))=\mu\,\big(B(m(1))-B(m(2))\big)$. So along solutions with $m(1)\ne m(2)$ that tend to $(m^*,m^*)$, $\mu$ tends to $A'(m^*)/B'(m^*)$ if $B'(m^*)\ne0$; if $B'(m^*)=0$, there are no such solutions, because $A'(m^*)>0$.
- At $m^*$, $A'=u'-m^*u''>u'=v'>B'$ when $B'>0$, so $\lambda>1$ and the implicit function theorem, uniform over the compact set of matrices, rules out local sunspots.
- When $\lambda\in(-1,0)$, vary $\Pi$ so that $\mu$ crosses $\lambda$; a bifurcation argument yields a branch of nonconstant solutions.

## Depends on

- [Stationary sunspot equilibrium](stationary-sunspot-equilibrium.md)

## Proof depends on

- [Stationary sunspot equilibrium](stationary-sunspot-equilibrium.md)

## Sources

- [Azariadis (1981), Self-fulfilling prophecies, Journal of Economic Theory 25(3), 380-396](https://doi.org/10.1016/0022-0531(81)90038-7)
