# Narrowing improves a bound while retaining inductiveness

Let $L$ be an ω-complete partial order with bottom, $F:L\to L$ monotone and preserving suprema of increasing ω-chains, and $\Delta$ a narrowing. Suppose $\operatorname{lfp}F\le a$ and $F(a)\le a$. Starting at $v_0=a$, iterate $v_{n+1}=v_n\Delta F(v_n)$. The sequence is decreasing and eventually constant. Each iterate satisfies

$$
\operatorname{lfp}F\le F(v_n)\le v_n.
$$

The starting bound can come from widening but need not do so. The decrease follows from the narrowing bounds applied to $F(v_n)\le v_n$.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, equations (10)–(12); appendix, Proposition 34, with the least element as basis.
