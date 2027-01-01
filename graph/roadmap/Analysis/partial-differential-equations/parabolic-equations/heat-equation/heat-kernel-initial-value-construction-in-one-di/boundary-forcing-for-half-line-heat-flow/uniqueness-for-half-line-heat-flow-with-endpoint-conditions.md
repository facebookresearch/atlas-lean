# Uniqueness for heat flow on a half-line with an endpoint condition

Let $k>0$ and $\sigma<T$. Let $v$ be a continuous function on $[0,\infty)\times[\sigma,T]$ with continuous derivatives $v_t,v_x,v_{xx}$ for $x>0$, $\sigma<t\le T$ (at $t=T$ from the left), such that $v_t=kv_{xx}$ there, $v(x,\sigma)=0$ for all $x\ge0$, and for every $\varepsilon>0$ there is $C_\varepsilon$ with $|v(x,t)|\le C_\varepsilon e^{\varepsilon x^2}$. Suppose that one of the following holds:

- $v(0,t)=0$ for all $t\in(\sigma,T]$;
- for every $t\in(\sigma,T]$ the one-sided derivative $v_x(0,t)$ exists and is $0$.

Then $v=0$.

In the second case nothing is assumed about the behavior of $v_x(x,t)$ for $x\downarrow0$ beyond the derivative at $x=0$ itself.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md), for the growth condition

## Proof depends on

None.

## Expansion

A further page can allow a larger class of growth, bounded by $\exp(ax^2)$ for one $a$, on short time intervals. The proof is a maximum principle with a barrier that has a positive derivative at the endpoint.

## Sources

- ATLAS, [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md), for the growth condition only. The statement and its proof are derived here.
