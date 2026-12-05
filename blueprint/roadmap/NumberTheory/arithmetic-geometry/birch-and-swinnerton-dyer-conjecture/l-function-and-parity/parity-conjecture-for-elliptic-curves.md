# Parity conjecture for elliptic curves over Q

The parity conjecture asserts that for every elliptic curve $E$ over $\mathbb{Q}$, the parity of its Mordell–Weil rank is governed by the global root number: $(-1)^{\operatorname{rk} E(\mathbb{Q})} = w(E)$.

**Conjecture (Parity conjecture).** Let $E$ be an elliptic curve over $\mathbb{Q}$ with Mordell–Weil rank $\operatorname{rk} E(\mathbb{Q})$ and global root number $w(E) \in \{1, -1\}$ in the functional equation $\Lambda(E, s) = w(E) \Lambda(E, 2 - s)$. Then

$$
(-1)^{\operatorname{rk} E(\mathbb{Q})} = w(E).
$$

In particular, whenever $w(E) = -1$, $E(\mathbb{Q})$ has odd rank and therefore contains infinitely many rational points.

## Expansion

This is an open conjecture. It follows directly from either of two deeper results:

- the weak Birch and Swinnerton-Dyer conjecture ($r = \operatorname{ord}_{s = 1} L(E, s)$) together with the functional equation identity $(-1)^{\operatorname{ord}_{s = 1} L(E, s)} = w(E)$;
- the unconditional Dokchitser–Dokchitser $p$-parity theorem $(-1)^{r_p(E/\mathbb{Q})} = w(E)$ combined with finiteness of $\text{Ш}(E/\mathbb{Q})[p^\infty]$ for any single prime $p$, which forces the divisible corank $s_p$ of $\text{Ш}(E/\mathbb{Q})[p^\infty]$ to vanish and hence gives $r_p(E/\mathbb{Q}) = \operatorname{rk} E(\mathbb{Q})$ directly.

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the Mordell–Weil rank $\operatorname{rk} E(\mathbb{Q})$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the global root number $w(E)$

## Proof depends on

- [Weak Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/weak-bsd-conjecture.md), which implies the parity conjecture via the functional equation
- [Parity of the order of vanishing at the centre of a functional equation](../../../zeta-l-functions/root-number-and-parity/neg-one-pow-analytic-order-nat-at-one-of.md), giving $(-1)^{\operatorname{ord}_{s=1} L(E, s)} = w(E)$

## Sources

- Tim Dokchitser and Vladimir Dokchitser, [*On the Birch–Swinnerton-Dyer quotients modulo squares*](https://doi.org/10.4007/annals.2010.172.567), Ann. of Math. 172 (2010), 567–596, §1.
- Henri Darmon, [*Rational Points on Modular Elliptic Curves*](https://doi.org/10.1090/cbms/101), CBMS Regional Conference Series in Mathematics 101, AMS, 2004, §2.5, pp. 20–21.
