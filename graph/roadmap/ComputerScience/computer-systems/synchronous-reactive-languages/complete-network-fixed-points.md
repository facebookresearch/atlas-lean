# Fixed points of the complete network and its equations

Fix a finite Boolean equation system and binary input $a$. Use the
complete network with $m$ coordinates and excitation map $F$. Take
$K=\{\bot,0,1\}$ with the information order, in which $\bot$ is below
the two incomparable bits, and order vectors coordinatewise.

Let $\widehat F:K^m\to K^m$ extend each excitation separately. It gives
a bit where all binary fillings of the unknown coordinates agree on that
excitation, and $\bot$ elsewhere. In the equations use negation fixing
$\bot$ and parallel disjunction, which gives $1$ if either argument is
$1$, gives $0$ on two zeros and gives $\bot$ otherwise.

Projection to the variable roots is an order isomorphism from the fixed
points of $\widehat F$ to solutions of these ternary equations. Its
inverse fills the input copies from $a$, evaluates each gate's expression
at the solution and assigns every wire its driver's value. This inverse
takes binary solutions to binary states. In particular the least network
fixed point projects to the least equation solution, also for an empty
system.

## Expansion

Check both inverse identities and monotonicity, including repeated
occurrences with the same driver. Verify that extending each gate on
its own wire coordinates implements parallel disjunction even when the
circuit has feedback.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [The least fixed point is a fixed point](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-eq.md)
- [The least fixed point lies below every prefixed point](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-le.md)

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.3.3, Figure 2.17, and §2.7.1, pp. 92–95 (not read; unverified).
