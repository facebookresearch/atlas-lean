# Relative completeness of Owicki's calculus over the natural numbers

Let $L$ extend the language of Peano arithmetic, with the usual interpretation on $\mathbb N$ and bounded-quantifier arithmetic definitions for the extra symbols. As in Apt's coding assumptions, finite sequences of natural numbers have injective codes, monotone under increasing or inserting entries, with coding and append expressible in $L$.

**Theorem.** For every GPL program $S$ in [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md) and every pair of $L$-assertions $P,Q$,

$$
\models\{P\}\,S\,\{Q\}\quad\Longrightarrow\quad \vdash_O\{P\}\,S\,\{Q\}.
$$

Here validity concerns only terminating runs. Derivability is in [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md), with all assertions true in the fixed interpretation available for consequence. In particular, reduction permits both deleting auxiliary assignments and removing true guards around single assignments. The number of components of each block is fixed by $S$.

## Depends on

- [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md)
- [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md)

## Proof depends on

- [Cook's relative completeness theorem for Hoare logic](../../hoare-style-program-logics-and-verification-conditions/hoare-logic/cook-s-relative-completeness-theorem-for-hoare.md), for the while-program case and the sequential bodies of awaits. The interpretation here is arithmetic on $\mathbb N$, not the integer example on that page.
- [Merging component histories in arithmetic parallel programs](merging-component-histories.md), for preservation of assertions across components and for their joint exit.

## Expansion

Apt's proof for a block $S=S_1\parallel\cdots\parallel S_n$ uses the program $S^*$ and the reachability condition of [Merging component histories in arithmetic parallel programs](merging-component-histories.md), including both fresh variables $z,u$ and a record for every executed await. It derives the triple for $z:=\langle\rangle;\,u:=0;\,S^*$ with the parallel rule and then applies reduction. The steps below are stated there without proof.

- **Assertions.** For each labelled occurrence $R$ of an instrumented component, let $K_R$ be the command remaining in that component just after $R$. At the root it is empty. In a sequence, the first part has the second part followed by the enclosing continuation, and the second part has the enclosing continuation. Either branch of a conditional inherits its continuation. A loop body returns to the loop followed by the loop's continuation. The empty command acts as an identity for sequencing. The entry assertion $e_R$ describes the states reachable with remaining command $R;K_R$ in that component, and the exit assertion $f_R$ those reachable with remaining command $K_R$, with no restriction on the other components' positions. As in the merging lemma, reachability leaves the final value of $u$ open, so neither assertion restricts $u$: a state belongs to the set when some run ends in a state that agrees with it on all variables except $u$. Express both sets by $L$-formulas, making the quantification over coded runs and remaining commands explicit. Apt states that this follows from his coded-history lemma.
- **Local conditions.** Verify the local conditions of [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md) for these labels by command form, including the continuation at a loop test, taking the root labels as the component's own precondition and postcondition. Apt leaves these checks to the reader.
- **Exit assertions under interference.** Show that running the body of an await of another component from a state satisfying $f_R$, the await's entry assertion and its guard ends in a state satisfying $f_R$. Apt proves the corresponding statement for entry assertions and calls this case analogous.
- **Instrumented triple.** Show that validity of $\{P\}\,S\,\{Q\}$ implies validity of $\{P\}\,S^*\,\{Q\}$ when $z,u$ are free in neither $P$ nor $Q$. Apt derives this from the soundness of the converse of reduction, which he calls easy to prove.

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, pp. 220–222 (interpretation, rules and coding assumptions, Lemma 1 for the local conditions), §3, pp. 222–223 (empty command and validity), §4, pp. 223–226 (relative completeness, remaining commands, assertions, use of sequential completeness, the checks left to the reader on p. 225, the analogous case and the converse of reduction on p. 226), §5, Lemmas 2–3, pp. 227–228 (coded steps and histories).
- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), IPDPS 2001, IEEE, author copy, §1, pp. 1–2 and §3, p. 4, for the distinction between the fixed-component result over the natural numbers and a uniform proof for a family.
