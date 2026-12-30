# Propagation of determined bits by the delay deadline

Fix any binary network with fixed input, $m\ge 0$ coordinates and
excitation map $F$. Extend each $F_i$ to $\widehat F_i$ by agreement
over all binary fillings of unknowns, returning $\bot$ on disagreement.
Starting with $x^0=(\bot,\ldots,\bot)$, set $x^{k+1}=\widehat F(x^k)$.

For every integer $k\ge 0$, each coordinate $i$ with $x^k_i=b\in\{0,1\}$,
each real $D>0$ and every history $h$ with this input and delay bound,

$$
h_i(t)=b\qquad\text{for every }t\ge kD.
$$

The initial state is unrestricted. At $k=0$ or $m=0$ there is no
determined coordinate to test.

## Expansion

Check propagation through the half-open excitation interval at equality
$t=kD$, including simultaneous changes. Test the bound on acyclic
networks by counting delay elements along a path.

## Depends on

- [Histories with up-bounded inertial delays](up-bounded-inertial-histories.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.5 and 2.9 (not read; unverified).
