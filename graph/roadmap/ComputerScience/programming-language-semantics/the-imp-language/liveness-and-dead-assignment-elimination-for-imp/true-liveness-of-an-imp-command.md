# True liveness of an IMP command

For an IMP command $c$ (see [Commands of IMP](../operational-semantics-of-imp/cmd.md)) and any set $X \subseteq \mathbb{N}$ of variable identifiers regarded as live after $c$, write $L_t(c,X)$ for the variables *truly live* before $c$. Unlike the analysis in [Live variables of an IMP command](live-variables-of-an-imp-command.md), true liveness does not add the variables read by an assignment when its target is dead.

Write $\mathrm{vars}(e)$ for the variables occurring syntactically in an expression $e$, as in [Variables of an IMP arithmetic expression](occurs.md) and [Variables of an IMP Boolean expression](occurs-2.md). Guards are not evaluated. The recursive equations are:

$$
\begin{aligned}
L_t(\mathtt{skip}, X) &= X,\\
L_t(x := a, X) &= \mathrm{vars}(a) \cup (X \setminus \{x\}) \text{ if } x \in X, \text{ and } X \text{ otherwise},\\
L_t(c_1 ; c_2, X) &= L_t(c_1, L_t(c_2, X)),\\
L_t(\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2, X) &= \mathrm{vars}(b) \cup L_t(c_1, X) \cup L_t(c_2, X),\\
L_t(\mathtt{while}\ b\ \mathtt{do}\ c, X) &= \mathrm{lfp}\bigl(Y \mapsto \mathrm{vars}(b) \cup X \cup L_t(c, Y)\bigr).
\end{aligned}
$$

For every command $c$, the map $X \mapsto L_t(c,X)$ is monotone for inclusion. In particular, the loop map $F(Y) = \mathrm{vars}(b) \cup X \cup L_t(c,Y)$ is monotone. Its least fixed point is taken in the complete lattice of sets of identifiers ordered by inclusion (see [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) and [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)).

Let $R(c)$ collect the variables read syntactically by $c$. It is empty for skip and equals $\mathrm{vars}(a)$ for $x := a$, even when $x$ is dead. A sequence takes the union of the two read sets. A conditional or loop takes the union of the guard variables and the read sets of its branches or body.

For a loop $w = \mathtt{while}\ b\ \mathtt{do}\ c$, put $Y_0 = \emptyset$ and $Y_{n+1} = F(Y_n)$ for $n \in \mathbb{N}$. If $X$ is finite (see [Finite set](../../../../SetTheory/finite-sets/finite-set.md)), then $X \cup R(w)$ is finite, every $Y_n$ is a subset of it, and $Y_k = Y_{k+1}$ for some $k \in \mathbb{N}$. For any $X$, even infinite, every $k$ with $Y_k = Y_{k+1}$ satisfies $Y_k = L_t(w,X)$.

## Remarks

The source's claims beyond the statement above.

A single pass through the loop body can miss a variable that becomes live on a later iteration (Nipkow and Klein, §10.4, Examples 10.22 and 10.33).

## Depends on

- [Commands of IMP](../operational-semantics-of-imp/cmd.md)
- [Arithmetic expressions of IMP](../operational-semantics-of-imp/aexp.md)
- [Boolean expressions of IMP](../operational-semantics-of-imp/bexp.md)
- [Variables of an IMP arithmetic expression](occurs.md)
- [Variables of an IMP Boolean expression](occurs-2.md)
- [Live variables of an IMP command](live-variables-of-an-imp-command.md)
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Kleene iteration from the bottom stabilizes on a finite partial order](../../dataflow-analysis-by-kleene-iteration/kildall-stabilizes.md)
- [A stable Kleene iterate is the least fixed point](../../dataflow-analysis-by-kleene-iteration/kildall-eq-lfp.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014, revision of January 21, 2026. Section 10.4, pp. 172–177: Examples 10.22 and 10.33 on repeated passes, the five equations and Lemma 10.30 on monotonicity (p. 174), Lemma 10.32 on stable iterates, the finite bound on p. 176 and Lemma 10.34 on iteration. Appendix A, p. 281, defines the read sets $R$ as $\mathrm{rvars}$.
