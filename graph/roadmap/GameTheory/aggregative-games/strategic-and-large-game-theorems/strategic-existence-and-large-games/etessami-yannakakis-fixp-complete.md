# Etessami-Yannakakis FIXP-completeness of Nash equilibrium

Etessami and Yannakakis classify the complexity of exact and strongly approximate Nash equilibria in games with three or more players: both are complete for the fixed-point classes FIXP and its approximation variant.

**Setting.** Inputs are finite normal-form games with a fixed number $n$ of players and rational payoffs in binary. FIXP is the class of real-valued total search problems reducible to finding a fixed point of a continuous map $F:[0,1]^k\to[0,1]^k$ given by an algebraic circuit with gates $+,-,\times,\div,\max,\min$ and rational constants, under polynomial-time reductions followed by separable linear transformations of the output. Its discrete counterpart $\mathrm{FIXP}_a$ consists of strong approximation problems: given also a rational $\varepsilon>0$ in binary, output a rational point $x$ with

$$
\|x-x^\ast\|_\infty\le\varepsilon\quad\text{for some exact solution }x^\ast.
$$

**Theorem (Etessami–Yannakakis 2010).** For every fixed $n\ge3$:

1. computing a Nash equilibrium of an $n$-player game is FIXP-complete;
2. computing a rational point within $\ell_\infty$ distance $\varepsilon$ of some Nash equilibrium is $\mathrm{FIXP}_a$-complete;
3. this strong approximation problem is at least as hard, under polynomial-time reductions, as the square-root-sum problem and as PosSLP.

For two players with rational payoffs, a rational equilibrium always exists and finding one lies in PPAD; other equilibria of the same game need not have rational coordinates.

## Expansion

- Membership: Nash equilibria are the fixed points of Nash's map, which is computed by an algebraic circuit using addition, multiplication, maximum and division by a positive normalizer.
- Hardness: simulate each gate of a FIXP circuit by a small gadget game whose equilibria compute the gate's value exactly, combining gadgets into a three-player game whose equilibria encode fixed points.
- Encode square-root sums and straight-line programs by games whose equilibrium coordinates are exponentially sensitive to these quantities, so strong approximation decides them.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Etessami, K., and Yannakakis, M. (2010). On the complexity of Nash equilibria and other fixed points. SIAM Journal on Computing 39, 2531-2597](https://doi.org/10.1137/080720826)
