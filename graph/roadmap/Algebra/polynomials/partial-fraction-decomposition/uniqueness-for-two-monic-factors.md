# Uniqueness of partial fractions over two monic factors

Let $R$ be a commutative ring with identity and let $L$ be a field containing
$R[t]$ via an injective unital ring homomorphism. Let $A,B\in R[t]$ be monic
and satisfy $SA+TB=1$ for some $S,T\in R[t]$. For $i=1,2$ let $P_i,U_i,V_i$
be polynomials over $R$ with $\deg U_i<\deg A$ and $\deg V_i<\deg B$,
where $\deg 0=-\infty$.

If the following equality holds in $L$, using the given embedding,

$$
P_1+\frac{U_1}{A}+\frac{V_1}{B}=P_2+\frac{U_2}{A}+\frac{V_2}{B},
$$

then $P_1=P_2$, $U_1=U_2$ and $V_1=V_2$. The denominators are fixed,
including when either is $1$.

## Sources

- Mathlib, [`Polynomial.quo_add_rem_div_add_rem_div_unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L490-L507).
