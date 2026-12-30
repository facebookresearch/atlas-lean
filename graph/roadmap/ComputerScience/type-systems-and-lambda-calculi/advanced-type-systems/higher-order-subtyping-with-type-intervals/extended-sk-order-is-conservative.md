# The extended SK order is conservative on pure terms

A pure SK term is $S$, $K$, or a binary application $s\,t$ of two pure terms. Application associates to the left. SK convertibility, written $=_{\mathrm{SK}}$, is the least equivalence relation compatible with application that contains the equations $S\,s\,t\,u=s\,u\,(t\,u)$ and $K\,s\,t=s$ for all pure terms $s,t,u$. A contraction uses either equation from left to right, at any position in a term.

Allow two extra constants $\bot$ and $\top$ to obtain the extended terms. Write $\le_{\mathrm{SK}}$ for the least reflexive, transitive relation on extended terms that is compatible with application in both arguments, contains both directions of the S and K equations instantiated by extended terms, and satisfies $\bot\le_{\mathrm{SK}}v$ and $v\le_{\mathrm{SK}}\top$ for every extended term $v$.

**Lemma.** For all pure SK terms $s,t$, if $s\le_{\mathrm{SK}}t$, then $s=_{\mathrm{SK}}t$.

## Proof sketch

Define two parallel reductions on extended terms, $\Rightarrow_{\le}$ and $\Rightarrow_{\ge}$. Both allow reflexivity, componentwise reduction of an application, and contraction of an S or K redex with parallel reduction of its arguments. The first additionally lets $\bot$ reduce to any extended term; the second lets $\top$ reduce to any extended term. Write $\Rightarrow_i^*$ for the reflexive transitive closure in direction $i$.

The two relations satisfy a mixed diamond: if $p\Rightarrow_{\le}a$ and $p\Rightarrow_{\ge}b$, there is a term $c$ with $a\Rightarrow_{\ge}c$ and $b\Rightarrow_{\le}c$. In an extremal-constant case, the other reduction of that constant must be reflexive. For componentwise steps, join the steps on the two subterms. When a root contraction meets a componentwise step, contract on the componentwise side using the joins of the arguments; in the S case use the same joined argument in both copies, and in the K case discard the second argument. When both steps contract at the root, they use the same contraction rule and the joined arguments again give a common result. Iterating the diamond gives the corresponding join for finite reduction sequences.

Induction on the order derivation now gives a term $w$ such that $s\Rightarrow_{\le}^* w$ and $t\Rightarrow_{\ge}^* w$. For a bottom comparison use the right endpoint as the join, and for a top comparison use the left endpoint. For a contraction or its reverse, use the contractum. Compatibility uses componentwise reduction. For transitivity, if the two comparisons share a middle term, apply the iterated mixed diamond to the two reductions out of that term and concatenate the resulting sequences.

Neither relation introduces an extremum into a pure term: the extra rules require an existing extremal constant. Thus both sequences from pure endpoints consist only of parallel SK contractions, which preserve SK convertibility. In particular, distinct pure terms with no S or K redex cannot be convertible: convertibility implies comparison in the extended order by its defining rules, and the join of two such normal forms would have to be identical to each of them.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, *A Theory of Higher-Order Subtyping with Type Intervals*, 2021, [published article](https://doi.org/10.1145/3473574); [extended version](https://arxiv.org/pdf/2107.01883v1), §6, p. 24, for pure SK syntax and equations, and p. 25, steps (3)–(4), for the extended order, parallel reductions, and conservativity used in the proof of Theorem 6.1.
- Used in the proof: [Order and parallel reductions on extended SK terms](https://arxiv.org/pdf/2107.01883v1#page=25), §6, steps (3)–(4), for the parallel-reduction argument detailed below
