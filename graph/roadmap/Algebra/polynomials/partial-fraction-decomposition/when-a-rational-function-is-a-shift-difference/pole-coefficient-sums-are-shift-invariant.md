# Sums of pole coefficients over an orbit of integer translations are unchanged by the shift

Let $L$ be a field and $F\in L(x)$. For $\gamma\in L$ and $j\ge1$ let $c_{\gamma,j}(F)\in L$ be the coefficient of $(x-\gamma)^{-j}$ in the expansion of $F$ as a formal Laurent series in $x-\gamma$. This expansion is found as follows: if $F=A/B$ with $A,B\in L[x]$, $B\ne0$, write $B(\gamma+t)=t^ru(t)$ with $r\ge0$, $u\in L[t]$ and $u(0)\ne0$. Then $u$ is invertible in $L[[t]]$, and the expansion is $t^{-r}A(\gamma+t)\,u(t)^{-1}$ with $t=x-\gamma$. For $\beta\in L$ let $\beta+\mathbb Z$ be the set of the elements $\beta+n\cdot1_L$ with $n\in\mathbb Z$, and put

$$
R_{\beta,j}(F)=\sum_{\gamma\in\beta+\mathbb Z}c_{\gamma,j}(F).
$$

The sum is finite, since $c_{\gamma,j}(F)=0$ unless $\gamma$ is a pole of $F$. Then $R_{\beta,j}:L(x)\to L$ is linear over $L$, and

$$
R_{\beta,j}\bigl(F(x+1)\bigr)=R_{\beta,j}\bigl(F(x)\bigr).
$$

So $R_{\beta,j}\bigl(G(x+1)-G(x)\bigr)=0$ for every $G\in L(x)$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for the substitution $x\mapsto x+1$

## Proof depends on

- [Units of the power series ring](../../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md), for the expansion at a point
- [A polynomial over an integral domain has at most as many roots as its degree](../../../zeros-of-polynomials/card-roots-le-degree.md), for the finite number of poles

## Expansion

Compare the statement with Lemma 2.4 of the article cited below, which treats one orbit at one order.

## Sources

- Shaoshi Chen and Michael F. Singer, [*Residues and telescopers for bivariate rational functions*](https://doi.org/10.1016/j.aam.2012.04.003), *Advances in Applied Mathematics* 49, no. 2 (2012), 111–133; in [arXiv:1203.4200v1](https://arxiv.org/pdf/1203.4200v1), Definition 2.3, p. 5, and Lemma 2.4, pp. 6–7: background, for the sum of the coefficients in one orbit.
- The statement in this form and its proof are derived here.
