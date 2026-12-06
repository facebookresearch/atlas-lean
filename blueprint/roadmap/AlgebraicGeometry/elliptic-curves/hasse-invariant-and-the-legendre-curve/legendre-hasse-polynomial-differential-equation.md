# The differential equation of the Legendre Hasse polynomial

For an odd prime $p$, the Legendre Hasse polynomial $H_p\in\mathbb F_p[t]$ satisfies

$$4t(1-t)H_p''(t)+4(1-2t)H_p'(t)-H_p(t)=0,$$

where primes mean formal polynomial derivatives.

## Proof sketch

With $m=(p-1)/2$, put $a_i=\binom mi^2$, extended by $a_{m+1}=0$. The coefficient of $t^i$ in the displayed combination is $4(i+1)^2a_{i+1}-(2i+1)^2a_i$. The binomial recurrence gives $(i+1)^2a_{i+1}=(m-i)^2a_i$ for $0\le i\le m$, including the endpoint. Since $2(m-i)=-(2i+1)$ in $\mathbb F_p$, each coefficient vanishes.

## Depends on

- [The binomial formula for the Legendre Hasse coefficient](legendre-hasse-coefficient-binomial-formula.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(c), proof, the operator on p. 150 and its reduction on p. 151.
