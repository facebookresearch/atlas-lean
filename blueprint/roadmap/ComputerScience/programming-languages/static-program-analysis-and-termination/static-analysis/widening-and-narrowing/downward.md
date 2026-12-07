# Narrowing improves a bound while retaining inductiveness

Let $L$ be an ω-complete partial order with bottom, $F:L\to L$ monotone and preserving suprema of increasing ω-chains, and $\Delta$ a narrowing. Suppose $\operatorname{lfp}F\le a$ and $F(a)\le a$. Starting at $v_0=a$, iterate $v_{n+1}=v_n\Delta F(v_n)$. The sequence is decreasing and eventually constant. Each iterate satisfies

$$
\operatorname{lfp}F\le F(v_n)\le v_n.
$$

The starting bound can come from widening but need not do so. The decrease follows from the narrowing bounds applied to $F(v_n)\le v_n$.

## Depends on

- [Widening and narrowing operators](operators.md)
- [Least fixed point of a Scott-continuous map](../../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [The least fixed point is a fixed point](../../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-eq.md): write $p=\operatorname{lfp}F$. Maintain $p\le v_n$ and $F(v_n)\le v_n$. Then $p=F(p)\le F(v_n)\le v_{n+1}\le v_n$. Monotonicity also gives $F(v_{n+1})\le F(v_n)\le v_{n+1}$, reestablishing the invariant at the next step.

Use the descending input sequence $x_0=a$, $x_{n+1}=F(v_n)$ for the narrowing chain condition: the first comparison is $F(a)\le a$, and the rest follow from monotonicity. The resulting narrowed sequence is $v_n$. Thus some adjacent iterates coincide; the recurrence then repeats the same value. This stopping test is $v_{n+1}=v_n$, **not** $F(v_n)=v_n$. For example a narrowing that always returns its first argument can leave a strict upper bound unchanged.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, equations (10)–(12); appendix, Proposition 34, with the least element as basis.
