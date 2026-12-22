# Widening operator on a partial order

On a partially ordered set a binary **widening** $\nabla$ bounds both its arguments above. For every increasing chain $x_0\le x_1\le\cdots$, the sequence $y_0=x_0$, $y_{i+1}=y_i\nabla x_{i+1}$ is not strictly increasing at every step.

The operator need not be a lattice join. The [guarded widening iteration](upward.md) and the [narrowing operator](narrowing.md) are defined separately.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, conditions (6)–(8), (10)–(11).
