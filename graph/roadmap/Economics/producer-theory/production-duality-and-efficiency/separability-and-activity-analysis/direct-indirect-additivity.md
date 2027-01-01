# Simultaneous direct and indirect additivity

Preferences that are additive both in quantities and in normalized prices are very special: up to monotone transformation they are of the homothetic CES or Cobb-Douglas family, so all income elasticities equal one, or all goods except one enter logarithmically.

**Setting.** Let $n\ge 3$ and let preferences on $\mathbb{R}^n_{++}$ be represented by a utility $u$ that is continuous, strictly increasing and strictly quasiconcave, with every good essential and smooth interior demands. Write $q=p/m\in\mathbb{R}^n_{++}$ for normalized prices and $v(q)$ for the indirect utility. Direct additivity means $u=\Phi\big(\sum_iu_i(x_i)\big)$; indirect additivity means $v=\Psi\big(\sum_iv_i(q_i)\big)$, with $\Phi$, $\Psi$ strictly monotone.

**Theorem (Houthakker 1960; Samuelson 1965; Hicks 1969).** Let the $u_i$ and $v_i$ be twice continuously differentiable with $u_i'>0$ and $v_i'\neq0$. Preferences are both directly and indirectly additive iff, up to the order of the goods, they are represented by one of

$$
u(x)=\sum_{i=1}^n a_i\,\frac{x_i^{\beta}}{\beta}\quad(\beta<1,\ \beta\neq 0),\qquad u(x)=\sum_{i=1}^n a_i\ln x_i,\qquad u(x)=u_1(x_1)+\sum_{i=2}^n a_i\ln x_i,
$$

with all $a_i>0$. In the first two cases demands are homothetic. The third case is homothetic only when $u_1$ is logarithmic too. For example, $u(x)=-1/x_1+\ln x_2+\ln x_3$ is strictly concave with smooth interior demands, $x_1$ is determined by $q_1(2x_1^2+x_1)=1$, and up to an additive constant $v(q)=-1/x_1+2\ln(1-q_1x_1)-\ln q_2-\ln q_3$ is additive, but the budget share $q_1x_1=1/(1+2x_1)$ changes with income.

## Expansion

- Sufficiency: compute the indirect utility of each form; it is additive in the $q_i$ up to a monotone transformation. In the third form $x_1$ depends on $q_1$ only, by $u_1'(x_1)(1-q_1x_1)=q_1\sum_{i\ge2}a_i$, and the other goods share the rest of the budget in fixed proportions.
- Necessity: direct additivity gives Frisch-type demand restrictions, $u_i'(x_i)/u_j'(x_j)=q_i/q_j$, while indirect additivity, via Roy's identity, gives the dual restrictions in normalized prices, $x_i=v_i'(q_i)/\sum_jq_jv_j'(q_j)$.
- If $q_iv_i'(q_i)$ is constant for all goods except possibly one, the dual restrictions fix the ratios of the budget shares of these goods, and the first restrictions then make each of their $u_i$ logarithmic. This is the second or the third form.
- Otherwise two of these functions, say for the goods $k$ and $l$, have a nonzero derivative at some prices. A change of $q_k$ alone then moves all $x_i$ with $i\ne k$ in the same proportion and keeps the ratios of their marginal utilities, so $x_iu_i''(x_i)/u_i'(x_i)$ is the same for all $i\ne k$. With $l$ in place of $k$ and $n\ge3$ it is the same for all goods, and since the quantities vary independently it is locally a constant $\beta-1$. Combining both families of restrictions thus forces common constant elasticities of substitution, which integrate to the CES form. This holds first on the product of two maximal open intervals of $q_k$ and $q_l$ on which the two derivatives do not vanish, with all other prices free. With $c=\beta-1$ and marginal utilities $A_ix_i^{c}$ there, the ratios of marginal utilities and Roy's identity give $q_iv_i'(q_i)=B_iq_i^{1+1/c}$ with $B_i\ne0$, and the exponent is not zero. So neither derivative can vanish at a finite positive end of its interval, and the two intervals contain all positive prices. Every positive bundle is demanded at its normalized gradient, so the form holds at all quantities.
- The Marshallian price elasticities of CES demand are not constant, except in the Cobb-Douglas case: they vary with the budget shares.

## Depends on

- [Weak and strong separability](weak-separability.md)
- [Indirect utility function](../../../consumer-theory/compensating-variation/indirect-utility.md)

## Proof depends on

- [Roy's identity](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/roy-s-identity.md)

## Sources

- Houthakker (1960), Additive preferences, Econometrica 28(2), 244-257: [doi:10.2307/1907719](https://doi.org/10.2307/1907719)
- Samuelson (1965), Econometrica 33(4), 781-796; Hicks (1969), Econometrica 37(2), 353-354 (cited from the original journal).
