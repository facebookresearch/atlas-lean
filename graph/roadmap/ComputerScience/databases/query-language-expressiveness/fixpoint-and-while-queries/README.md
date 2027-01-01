# Fixpoint and while queries

Fixpoint and while queries and the complexity classes they capture, in two frameworks kept apart. The first is the active-domain framework of Abiteboul, Hull and Vianu, in which while queries and partial fixpoints may be undefined. The second is the finite-structure framework of Libkin, in which quantifiers range over the universe and an unstable partial fixed point is empty. No statement relates the two frameworks: such a comparison would have to align the universe with the active domain and the treatment of undefined queries, and pass between a successor relation and a linear order.

### Active-domain framework

The languages are defined in [While and inflationary while query languages](../while-and-inflationary-while-queries.md) and [Partial and inflationary fixpoint logic](../partial-and-inflationary-fixpoint-logic.md), and compared in [Equivalence of while+ with CALC+μ+ and while with CALC+μ](../equivalence-of-while-and-fixpoint-logics.md).

- [Inflationary and noninflationary Datalog with negation](inflationary-and-noninflationary-datalog-with-negation.md)
- [The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent](fixpoint-queries.md)
- [The while queries: while, partial fixpoint logic and noninflationary Datalog are equivalent](while-queries.md) — on inputs with nonempty active domain
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)
- [Ordered databases](ordered-databases.md)
- [The fixpoint queries are complete in PTIME and the while queries in PSPACE](data-complexity-of-fixpoint-and-while-queries.md)
- [Fixpoint expresses the total qptime queries and while the total qpspace queries on ordered databases](fixpoint-and-while-on-ordered-databases.md)
- [Every total while query is a fixpoint query if and only if PTIME equals PSPACE](while-equals-fixpoint-iff-ptime-equals-pspace.md)
- [Stratified Datalog with negation is strictly weaker than the fixpoint queries](stratified-datalog-is-weaker-than-fixpoint.md)
- [Stratified and well-founded Datalog with negation express the total qptime queries on ordered databases](stratified-and-well-founded-datalog-on-ordered-databases.md)

### Finite-structure framework

The structures, the first-order formulas and the queries they define are those of [First-order logic on finite structures and the queries it defines](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md). In the more general finite-vocabulary convention (Libkin, §2.1), constants denote elements and isomorphisms preserve them and all relations. An $m$-ary query assigns $Q(\mathfrak A)\subseteq A^m$ with $Q(\mathfrak B)=h[Q(\mathfrak A)]$ for every isomorphism $h:\mathfrak A\to\mathfrak B$ acting coordinatewise. A formula with $m$ designated variables defines the tuples satisfying it; $m=0$ gives the Boolean case. The capture statements here use the linked relational convention.

- [Least, inflationary and partial fixed point logics](least-inflationary-and-partial-fixed-point-logics.md)
- [Least, inflationary and partial fixed points of a monotone operator coincide](fixed-points-of-a-monotone-operator-coincide.md)
- [Logics capturing a complexity class](logics-capturing-a-complexity-class.md)
- [Inflationary and least fixed point logics are equivalent](inflationary-and-least-fixed-point-logics-are-equivalent.md)
- [LFP and IFP capture PTIME on ordered structures](least-fixed-point-logic-captures-ptime-on-ordered-structures.md)
- [PFP captures PSPACE on ordered structures](partial-fixed-point-logic-captures-pspace-on-ordered-structures.md)
- [LFP equals PFP if and only if PTIME equals PSPACE](least-equals-partial-fixed-point-logic-iff-ptime-equals-pspace.md)
