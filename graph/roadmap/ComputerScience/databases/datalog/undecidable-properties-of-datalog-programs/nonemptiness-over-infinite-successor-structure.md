# Datalog nonemptiness over an infinite successor structure is undecidable

**Theorem.** For every fixed infinite successor structure $\mathcal B=(B,S^{\mathcal B},N^{\mathcal B})$, the Datalog nonemptiness problem over $\mathcal B$ is undecidable. More precisely, fix an enumeration $b_0,b_1,\ldots$ of $B$ without repetitions, with $S^{\mathcal B}=\{(b_i,b_{i+1}):i\geq 0\}$ and $N^{\mathcal B}=\{b_0\}$. There is no algorithm that, given a finite Datalog program $\Pi$ over $\mathcal B$ and an intensional predicate symbol $P$ of $\Pi$, decides whether $P_\infty^{\Pi,\mathcal B}$, the interpretation of $P$ in the least fixed point, is nonempty. The only permitted extensional symbols are the binary successor $S$ and the unary predicate $N$ naming the first element. The structure is fixed and is not part of the input.

## Depends on

- [Successor structures](successor-structures.md)
- [Datalog nonemptiness over a fixed structure](datalog-nonemptiness-over-a-fixed-structure.md)
- [Datalog programs and the immediate consequence operator](../datalog-programs-and-the-immediate-consequence-operator.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Datalog simulates Turing machines on an infinite successor structure](turing-machine-simulation-on-infinite-successor-structures.md)
- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Proof

Given a deterministic single-tape machine and its finite input, build a machine $M$ that starts on a blank one-sided tape, writes the given input, and simulates the original machine. If the original tape extends in both directions, physical cell $i\geq 0$ can store virtual cells $i$ and $-i-1$ on two tracks. A marker on physical cell $0$ lets the finite control switch tracks without moving when the virtual head crosses between cells $-1$ and $0$. The prelude writes the input on the nonnegative track and returns the head to the origin before starting the simulation. Send every halting outcome, including an undefined transition if the original machine convention allows one, to a single designated halt state; every other state has a transition for each tape symbol. Thus $M$ reaches its halt state exactly when the original machine halts on the given input.

Apply the simulation lemma to construct the finite program $\Pi_M$. Its nullary intensional predicate $\operatorname{accept}$ is nonempty exactly when $M$ reaches that state. Deciding nonemptiness for $(\Pi_M,\operatorname{accept})$ on the fixed structure $\mathcal B$ would therefore decide the single-tape halting problem. The construction needs only the program's finite rule text, not a representation of the elements of $B$.

## Remarks

The paper formulates the decision question as emptiness; a decider for either answer gives a decider for the other by reversing its output. On every fixed finite relational structure the problem is in EXPTIME. It is also in EXPTIME on every fixed strict linear order, finite or infinite, and is EXPTIME-complete when the order has at least two elements. The linear-order result uses the strict order as the sole extensional relation, not a vocabulary containing successor.

## Sources

- Martin Grohe and Goetz Schwandtner, “The Complexity of Datalog on Linear Orders,” *Logical Methods in Computer Science* 5(1), Paper 4 (2009), <https://arxiv.org/pdf/0902.1179v2>. Proposition 4.3 (Section 4, p. 7) states the undecidability result; the successor structure and simulation are described on p. 6. Section 2.3 (p. 4) defines the fixed-structure problem. For the contrast, see Section 4 (pp. 5–6) for finite structures and Section 1 (p. 2), Corollary 4.2 (p. 7), and Theorem 6.4 (p. 13) for strict linear orders.
