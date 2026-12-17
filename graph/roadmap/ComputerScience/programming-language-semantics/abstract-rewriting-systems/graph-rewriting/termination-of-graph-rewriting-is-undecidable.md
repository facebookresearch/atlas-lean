# Termination of graph rewriting is undecidable

There is no algorithm that decides, given a graph rewriting system in the double-pushout approach (a finite label alphabet and a finite set of rules), whether the system is terminating, that is, whether no infinite derivation of finite graphs exists.

**Theorem.** The following problem is undecidable. Input: a graph rewriting system $\mathcal{G} = \langle \mathcal{C}, \mathcal{R} \rangle$ in the sense of [double-pushout graph rewriting systems](double-pushout-graph-rewriting-systems.md), with the label alphabet $\mathcal{C}$ and the finite rule set $\mathcal{R}$ both part of the input. Question: is $\mathcal{G}$ terminating, that is, is there no infinite derivation $G_0 \Rightarrow_{\mathcal{R}} G_1 \Rightarrow_{\mathcal{R}} \cdots$ from any finite graph $G_0$ over $\mathcal{C}$?

## Depends on

- [Double-pushout graph rewriting systems](double-pushout-graph-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [A reset rule recurs at one control vertex](reset-recurrence-at-a-control-vertex.md)

## Expansion

The reduction begins with a nonempty Post correspondence instance $L = \langle (u_1,v_1),\dots,(u_n,v_n)\rangle$ in which no pair consists of two empty words. The restricted undecidability result and the explicit double-pushout construction of $\mathcal G(L)$ remain prerequisites. The construction uses separate edge labels for letters, indices $1,\dots,n$, and three markers, and four groups of rules, each with one control vertex labeled $l$ or $r$ on each side.

Lemma 3.1 constructs a positive-length cyclic derivation from a Post correspondence solution, giving the forward implication. For Lemma 3.2, [reset recurrence at a control vertex](reset-recurrence-at-a-control-vertex.md) supplies the inference from termination without the unique $\mathcal R_4$ rule to infinitely many applications of that rule at one tracked control vertex. The proof that the fragment $\mathcal R_1 \cup \mathcal R_2 \cup \mathcal R_3$ terminates remains a prerequisite. Lemma 3.3 uses index chains and connectedness to show that an infinite derivation starting from a connected graph has exactly one control vertex throughout. Lemma 3.4 restricts an infinite derivation to a connected component and identifies the steps between successive resets there. The rule shapes then give $u_{i_1}\cdots u_{i_k}=v_{i_1}\cdots v_{i_k}$ for $k\ge 1$, completing the converse and hence the equivalence between solvability of $L$ and nontermination of $\mathcal G(L)$.

The motivating example is separate from the reduction: the string rule $ab\to ba$ terminates on finite strings, but its direct graph translation can run indefinitely on a directed cycle. The comparison with term rewriting also matters: a graph rule has no direct counterpart to the copying of an arbitrary substituted subterm by a nonlinear term rule.

## Sources

- Detlef Plump, "Termination of graph rewriting is undecidable", *Fundamenta Informaticae* 33(2), 201–209, 1998, <https://doi.org/10.3233/FI-1998-33204>; read as the accepted version, <https://eprints.whiterose.ac.uk/id/eprint/243324/>, which carries the journal's numbering: Theorem 3.1 and its proof (Lemmas 3.1–3.4).
