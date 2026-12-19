# Simultaneous direct and indirect additivity

Preferences that are additive both in quantities and in normalized prices are very special: up to monotone transformation they are of the homothetic CES or Cobb-Douglas family, so all income elasticities equal one.

**Setting.** Let $n\ge 3$ and let preferences on $\mathbb{R}^n_{++}$ be represented by a utility $u$ that is continuous, strictly increasing and strictly quasiconcave, with every good essential and smooth interior demands. Write $q=p/m\in\mathbb{R}^n_{++}$ for normalized prices and $v(q)$ for the indirect utility. Direct additivity means $u=\Phi\big(\sum_iu_i(x_i)\big)$; indirect additivity means $v=\Psi\big(\sum_iv_i(q_i)\big)$, with $\Phi$, $\Psi$ strictly monotone.

**Theorem (Houthakker 1960; Samuelson 1965; Hicks 1969).** Preferences are both directly and indirectly additive iff they are represented by

$$
u(x)=\sum_{i=1}^n a_i\,\frac{x_i^{\beta}}{\beta}\quad(\beta<1,\ \beta\neq 0)\qquad\text{or}\qquad u(x)=\sum_{i=1}^n a_i\ln x_i,
$$

with all $a_i>0$. In particular demands are homothetic.

## Expansion

- Sufficiency: compute the indirect utility of each form; it is additive in the $q_i$ up to a monotone transformation.
- Necessity: direct additivity gives Frisch-type demand restrictions, while indirect additivity, via Roy's identity, gives the dual restrictions in normalized prices.
- Combining both families of restrictions with uniqueness of additive representations for at least three essential goods forces constant, equal price elasticities, which integrate to the CES or Cobb-Douglas forms.

## Depends on

- [Weak and strong separability](weak-separability.md)
- [Indirect utility function](../../../consumer-theory/compensating-variation/indirect-utility.md)

## Proof depends on

- [Roy's identity](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/roy-s-identity.md)

## Sources

- Houthakker (1960), Additive preferences, Econometrica 28(2), 244-257: [doi:10.2307/1907719](https://doi.org/10.2307/1907719)
- Samuelson (1965), Econometrica 33(4), 781-796; Hicks (1969), Econometrica 37(2), 353-354 (cited from the original journal).
