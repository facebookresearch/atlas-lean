# Constructiveness and bounded stabilization of complete networks

Let $C$ be a finite system of Boolean equations with fixed binary input
$a$. Use negation and parallel disjunction after expanding conjunctions.
Order Scott's Booleans by information, with $\bot$ below the incomparable
bits. Negation fixes $\bot$ and disjunction returns $1$ if either argument
is $1$, $0$ on two zeros and $\bot$ otherwise. The circuit is constructive
for $a$ exactly when the least fixed point of the equation map gives
every variable a bit. Let $m$ count all input copies, gates and wires
of the complete network.

For each real $D>0$, constructiveness for $a$ is equivalent to the
existence of a binary network state $s$ and a finite real $T\ge 0$ such
that every history $h$ with input $a$ and delay bound $D$ satisfies

$$
h(t)=s\qquad\text{for all }t>T.
$$

One state and one bound must work for every initial state and every
admissible timing, on all coordinates including hidden ones. The truth
of the test is independent of $D$, though $T$ may depend on $D$.
When the test holds, one can take $T=mD$, including $T=0$ for the
empty network. The common state has input copies equal to $a$, gates
equal to the values of their expressions in the least solution and
wires equal to their drivers. Its roots give the unique Boolean solution.

## Expansion

Check the universal quantifiers on $X=X$ and compare uniqueness with
stabilization on Hamlet, $X=X\lor\neg X$. Test agreement on designated
outputs separately from agreement on the entire network. Keep examples
with delay-free wires separate from this translation.

Verify the direct argument by finite propagation and simultaneous changes.
For comparison, check the route through arbitrarily late visits and
ternary simulation separately.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Histories with up-bounded inertial delays](up-bounded-inertial-histories.md)
- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)
- [Fixed points of the complete network and its equations](complete-network-fixed-points.md)
- [Propagation of determined bits by the delay deadline](determined-bits-by-the-delay-deadline.md)
- [Periodic histories for undetermined coordinates](periodic-histories-of-undetermined-coordinates.md)

## Related topics

- [Outcomes and arbitrarily late visits](outcomes-and-arbitrarily-late-visits.md)
- [Ternary simulation over all binary starts](ternary-simulation-over-all-starts.md)

## Sources

The references remain unverified here.

The network-wide equivalence for the history convention above is derived here. The references below give background and conventions, not a proof of this formulation.

- S. A. Edwards, [*Making Cyclic Circuits Acyclic*](https://www.cs.columbia.edu/~sedwards/papers/edwards2003making.pdf), DAC 2003, §1, p. 159: the fixed-input test starting with unknown internal nodes, its least-fixed-point interpretation and the connection to unique stabilization. This overview does not supply the numerical cutoff or the translation proof.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76. Guide to the model and proof steps: §§2.3.1–2.3.2, Definitions 2.1, 2.3, 2.5, 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 for vertices, delays, histories, the cutoff and outcomes; §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 for ternary simulation; Definition 2.20 and Theorems 2.22 and 2.24 for output stability and changes of bound; §2.7.1, pp. 92–95, Propositions 2.81 and 2.84 and Lemmas 2.82–2.83 for the complete-network witness, monotonicity and comparison on outputs. Theorem 2.12 and the convention after it use the fixed cutoff $(2^m-2)D$, not the arbitrarily late test proposed here. These are leads for the expansion, not a proof of the target as posed here.
- G. Berry, [*The Foundations of Esterel*](https://doi.org/10.7551/mitpress/5641.003.0021), in *Proof, Language, and Interaction*, MIT Press (2000), for Hamlet, §5.5 and Figure 5, and for the related stabilization criterion, §5.6, Theorem 1 (not read; unverified).
- T. R. Shiple, G. Berry and H. Touati, [*Constructive Analysis of Cyclic Circuits*](https://doi.org/10.1109/EDTC.1996.494321), ED&TC 1996, pp. 328–333, for logical correctness versus electrical stabilization, §1.2 (not read; unverified).
