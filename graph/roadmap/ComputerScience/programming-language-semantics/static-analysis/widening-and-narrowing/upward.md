# Guarded widening iteration reaches a sound bound

Let $L$ be an ω-complete partial order with bottom, $F:L\to L$ monotone and preserving suprema of increasing ω-chains, and $\nabla$ a widening. Set $u_0=\bot$. If $F(u_n)\le u_n$, put $u_{n+1}=u_n$; otherwise put $u_{n+1}=u_n\nabla F(u_n)$. Then $u_n$ is eventually constant at a value $a$ satisfying

$$
F(a)\le a,\qquad \operatorname{lfp}F\le a.
$$

The recurrence stops extrapolating as soon as the current approximation contains its image.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, equations (6)–(9); appendix, Proposition 33, specialized to the least element as starting point.
