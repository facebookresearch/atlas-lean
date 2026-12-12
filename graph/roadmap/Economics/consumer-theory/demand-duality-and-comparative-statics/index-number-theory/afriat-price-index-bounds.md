# Afriat nonparametric price index bounds

Finite demand data consistent with homothetic utility maximization pin the true price index between two chain-product bounds. Every value in that interval is the exact index of some homothetic utility rationalizing the data, and the interval refines the Paasche–Laspeyres bracket.

**Setting.** Data $(p^t,q^t)$, $t=1,\dots,T$, with $p^t\in\mathbb{R}^N_{++}$ and $q^t\in\mathbb{R}^N_+\setminus\{0\}$. Put $L_{t\to s}=p^s\cdot q^t/p^t\cdot q^t$, and for $t\ne s$ let $M_{ts}$ be the infimum of $L_{i_0\to i_1}L_{i_1\to i_2}\cdots L_{i_{k-1}\to i_k}$ over chains $t=i_0,i_1,\dots,i_k=s$. Under the cycle assumption of the theorem it is a minimum, since removing a cycle does not increase the product; a cycle of product less than $1$ would make it $0$. A rationalizer is a continuous, nondecreasing, concave, linearly homogeneous $f$, positive on $\mathbb{R}^N_+\setminus\{0\}$, with $f(q^t)\ge f(q)$ whenever $p^t\cdot q\le p^t\cdot q^t$; $c$ denotes its unit cost function.

**Theorem (Afriat 1977).** Suppose every cycle product of the $L_{t\to s}$ is at least $1$. Then for all $s\ne t$,

$$
\Big\{\frac{c(p^s)}{c(p^t)}: f\text{ a rationalizer}\Big\}=\Big[\frac{1}{M_{st}},\,M_{ts}\Big],
$$

and $p^s\cdot q^s/p^t\cdot q^s\le 1/M_{st}\le M_{ts}\le L_{t\to s}$.

## Expansion

- For a rationalizer, scaling $q^t$ onto the budget at $p^s$ gives $c(p^s)\le c(p^t)L_{t\to s}$; chaining yields both bounds.
- Conversely, numbers $\pi_t>0$ with $\pi_s\le\pi_tL_{t\to s}$ define $f(q)=\min_t p^t\cdot q/\pi_t$, a rationalizer with $c(p^t)=\pi_t$.
- In logarithms the system is a set of difference constraints with no negative cycle; shortest-path potentials attain both endpoints and convexity fills the interval.
- The one-step chains give the Laspeyres and Paasche comparisons.

## Depends on

- [Varian homothetic axiom of revealed preference](varian-homothetic-axiom.md)
- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Revealed preference relations](../demand-systems-and-integrability/revealed-preference-relations.md)

## Proof depends on

- [Varian homothetic axiom of revealed preference](varian-homothetic-axiom.md)

## Sources

- Afriat (1977), The Price Index, Cambridge University Press.
- [Related record: The Price Index, The Canadian Journal of Economics 12 (1979), 113 (a journal record about the book, not the book itself)](https://doi.org/10.2307/134581)
- [Varian (1983), Non-Parametric Tests of Consumer Behaviour, The Review of Economic Studies 50, 99–110 (homothetic rationalization conditions)](https://doi.org/10.2307/2296957)
