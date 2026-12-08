# Deciding quadratic word equations in at most two unknowns with length constraints

For instance, the [length pairs of $XabY=YabX$](../../word-equations-with-length/part-02/quadratic-length-abstraction-not-presburger.md) are not semilinear when $a\ne b$. Nevertheless, one can decide whether the solution lengths of any quadratic equation in at most two unknowns meet a given semilinear set.

Let $A$ be a nonempty finite alphabet, and let $X_1,\ldots,X_d$ be the distinct unknowns occurring in a single [word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md) $U=V$, where $0\le d\le2$. Assume the equation is **quadratic**: every unknown occurs at most twice across $U$ and $V$ together. Constants may repeat arbitrarily. A substitution $h$ fixes constants and assigns a word of $A^*$, possibly empty, to each unknown.

An input set $S\subseteq\mathbb N^d$ is given as a finite union of linear sets. Each linear set has a base vector $b$ and finitely many period vectors $p_i$ in $\mathbb N^d$; its members are the vectors $b+\sum_i n_i p_i$ with $n_i\in\mathbb N$, including zero coefficients. The empty union is allowed. Day and Konefal prove that an algorithm decides whether

$$
\exists h\quad h(U)=h(V)\quad\text{and}\quad (|h(X_1)|,\ldots,|h(X_d)|)\in S.
$$

Equivalently one may specify $S$ by an existential Presburger formula: the finite-union and Presburger presentations convert effectively. This equivalence concerns decidability, not the cost of conversion. If there are no unknowns, compare the two constant words and check the empty tuple against $S$. For two unknowns there is no requirement on how their occurrences are interleaved. Neither additional regular constraints on their **words** nor extra unknowns are part of this statement.

## Depends on

- [Restricted classes of word equations](../../word-equations-with-length/part-02/restricted-classes-of-word-equations.md)
- [Length constraints and their semantics](../../word-equations-with-length/part-01/length-and-regular-constraints.md)
- [Semilinear sets and Presburger descriptions](../../../../../ComputerScience/concurrency-and-distributed-systems/petri-nets-and-concurrency-models/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)

## Proof depends on

- [Semilinear sets and Presburger descriptions](../../../../../ComputerScience/concurrency-and-distributed-systems/petri-nets-and-concurrency-models/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)

## Expansion

The source recasts the constrained problem as halfspace reachability in a matrix semigroup. To expand the proof, identify the matrices and initial data associated with an equation, state the equivalence between a successful reachability instance and an admissible length vector, and isolate the decision result for the two-unknown quadratic case. A decision method for these instances would not by itself give a procedure for arbitrary matrix-semigroup reachability.

## Sources

- Joel D. Day and Matthew Konefal, [Word Equations with Length Constraints via Weak Arithmetics and Matrix Reachability Problems](https://doi.org/10.1007/978-3-032-09524-4_4), *Reachability Problems* (RP 2025), pp. 51–67, published abstract: the decision problem, the at-most-two-unknown quadratic restriction and the halfspace-reachability formulation.
- Anthony W. Lin and Rupak Majumdar, [Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility](https://arxiv.org/abs/2007.15478v6), *Logical Methods in Computer Science* 17(4), 2021, Theorem 3.5 and Lemma 3.6 (the nonsemilinear example, not the decision procedure).
- Seymour Ginsburg and Edwin H. Spanier, [Semigroups, Presburger formulas, and languages](https://doi.org/10.2140/pjm.1966.16.285), *Pacific Journal of Mathematics* 16 (1966), Theorem 1.3 (effective equivalence of presentations of semilinear sets).
