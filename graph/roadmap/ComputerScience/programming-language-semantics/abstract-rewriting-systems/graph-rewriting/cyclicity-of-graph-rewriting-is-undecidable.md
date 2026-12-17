# Cyclicity of graph rewriting is undecidable

There is no algorithm that decides, given a graph rewriting system in the double-pushout approach, whether it is cyclic, that is, whether some derivation of the system passes through the same graph twice.

**Theorem.** The following problem is undecidable. Input: a graph rewriting system $\mathcal{G} = \langle \mathcal{C}, \mathcal{R} \rangle$ in the sense of [double-pushout graph rewriting systems](double-pushout-graph-rewriting-systems.md). Question: is $\mathcal{G}$ cyclic, that is, does it admit a derivation $G_0 \Rightarrow_{\mathcal{R}} \cdots \Rightarrow_{\mathcal{R}} G_m$ in which $G_i \cong G_j$ for some $i < j$?

## Depends on


- [Double-pushout graph rewriting systems](double-pushout-graph-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Cyclic](cyclic.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Connected witnesses for graph rewriting nontermination](connected-witness-for-nontermination.md)

## Expansion

Use the reduction from [termination](termination-of-graph-rewriting-is-undecidable.md): specify the label alphabets and four rule families of $\mathcal{G}(L)$ for a Post correspondence instance $L$ in which no pair consists of two empty words. For the forward direction, the proof of Lemma 3.1 constructs a positive-length derivation returning to its initial graph up to isomorphism from a solution of $L$.

For the converse, repeating such a block gives an infinite derivation. Verify from the encoding that both sides of every rule are connected; the [connected-witness theorem](connected-witness-for-nontermination.md) then reduces the argument to an infinite derivation on connected graphs. Lemma 3.2 yields a control node to which the reset rule in $\mathcal{R}_4$ is applied infinitely often. Lemma 3.3 gives exactly one control node in each graph of the connected derivation. The rest of Lemma 3.4 forces a block with prescribed graph shapes: a reset, $m$ steps from $\mathcal{R}_1$, one step from $\mathcal{R}_2$, and $m$ steps from $\mathcal{R}_3$, with $m\ge 1$. Finally, the proof of Theorem 3.1 reads a nonempty solution of $L$ from the indices of the first-family steps that consume two paths carrying the same word. Together these steps show that $\mathcal{G}(L)$ is cyclic exactly when $L$ has a solution.

## Sources

- Detlef Plump, "Termination of graph rewriting is undecidable", *Fundamenta Informaticae* 33(2), 201–209, 1998, <https://doi.org/10.3233/FI-1998-33204>; read as the accepted version, <https://eprints.whiterose.ac.uk/id/eprint/243324/>, which carries the journal's numbering: Theorem 4.1 and the remarks following it.
