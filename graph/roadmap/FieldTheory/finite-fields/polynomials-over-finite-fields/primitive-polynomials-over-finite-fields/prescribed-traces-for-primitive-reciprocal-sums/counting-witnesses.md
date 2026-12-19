# The exact character count for a primitive reciprocal sum

Let $q$ be a prime power, $n\ge1$, $k=\mathbb F_q$ and $K=\mathbb F_{q^n}$. For $e\mid(q^n-1)$ positive and $a,b\in k$, let $N_e=N_e(a,b)$ count the $\xi\in K^\times$ with traces $T(\xi)=a$, $T(\xi^{-1})=b$ and with $\xi+\xi^{-1}$ $e$-free. With the multiplicative-character sum $P(d,y)$ of [Detecting power freeness by multiplicative characters](multiplicative-indicator.md), where every multiplicative character, the trivial one included, is extended to $K$ by $\psi(0)=0$ (so $P(d,0)=0$ for every $d$), the canonical nontrivial additive character $\lambda$ of $k$ from [An additive-character test for both prescribed traces](two-trace-indicator.md) and its trace lift $\widehat\lambda$, the exact count is

$$N_e=\frac{\theta(e)}{q^2}\sum_{\xi\in K^\times}\sum_{d\mid e}P(d,\xi+\xi^{-1})\sum_{u,v\in k}\lambda(-ua-vb)\widehat\lambda(u\xi+v\xi^{-1}).$$

Equivalently it is the sum over nonzero $\xi$ of the product $P_e(\xi+\xi^{-1})L(\xi)$. At $e=q^n-1$ write $N=N_{q^n-1}$; it counts primitivity of **the sum**, not of $\xi$. A zero reciprocal sum is not counted.

## Depends on

- [Power freeness in the multiplicative group of a finite field](power-freeness.md)
- [Detecting power freeness by multiplicative characters](multiplicative-indicator.md)
- [An additive-character test for both prescribed traces](two-trace-indicator.md)

## Proof depends on

- [Detecting power freeness by multiplicative characters](multiplicative-indicator.md)
- [An additive-character test for both prescribed traces](two-trace-indicator.md)

## Expansion

Multiply the two indicators pointwise and sum over $K^\times$. In the multiplicative factor the argument is $\xi+\xi^{-1}$ for every divisor; replacing it by $\xi$ changes which witnesses are counted. Expanding the additive indicator then gives the inner double sum.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §3, p. 3, definition of $N_e$; proof of Theorem 3.1, p. 4, equation (2) at full order and the general-divisor display immediately before equation (3). Published in *Finite Fields and Their Applications* 84 (2022), 102094.
