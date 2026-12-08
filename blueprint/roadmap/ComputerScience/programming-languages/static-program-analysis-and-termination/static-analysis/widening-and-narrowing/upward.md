# Guarded widening iteration reaches a sound bound

Let $L$ be an ω-complete partial order with bottom, $F:L\to L$ monotone and preserving suprema of increasing ω-chains, and $\nabla$ a widening. Set $u_0=\bot$. If $F(u_n)\le u_n$, put $u_{n+1}=u_n$; otherwise put $u_{n+1}=u_n\nabla F(u_n)$. Then $u_n$ is eventually constant at a value $a$ satisfying

$$
F(a)\le a,\qquad \operatorname{lfp}F\le a.
$$

The recurrence stops extrapolating as soon as the current approximation contains its image.

## Depends on

- [Widening and narrowing operators](operators.md)
- [Least fixed point of a Scott-continuous map](../../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [The least fixed point lies below every prefixed point](../../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-le.md): it suffices to reach the guard $F(u_n)\le u_n$. The widening bounds make $u_n$ increasing, and each failed guard gives a **strict** increase: equality would already imply $F(u_n)\le u_n$.

To apply the chain condition, suppose the guard never holds. Use the input sequence $x_0=\bot$, $x_{n+1}=F(u_n)$. Its first inequality uses bottom; the rest use monotonicity of $F$. The sequence widened from these inputs is precisely $u_n$, by induction and the failed guards. It cannot be strict at every step. Therefore some guard holds, and the deterministic guarded recurrence repeats that value forever. The conclusion is a prefixed point, not necessarily a fixed point of $F$.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, equations (6)–(9); appendix, Proposition 33, specialized to the least element as starting point.
