# Lin-Zhao: answer sets are the models of completion plus loop formulas

For a finite normal logic program, a set of atoms is an answer set exactly when it satisfies Clark's completion together with the loop formulas of all loops of the positive dependency graph, which reduces answer set computation to propositional satisfiability.

**Theorem (Lin and Zhao, 2004).** Let $P$ be a finite propositional normal logic program, with rules $r$ of the form $p \leftarrow q_1, \dots, q_m, \mathit{not}\ s_1, \dots, \mathit{not}\ s_n$; write $\mathrm{head}(r) = p$, $\mathrm{pos}(r) = \{q_1, \dots, q_m\}$ and $\mathrm{body}(r) = q_1 \wedge \dots \wedge q_m \wedge \neg s_1 \wedge \dots \wedge \neg s_n$. *Clark's completion* $\mathrm{Comp}(P)$ consists of $p \leftrightarrow \bigvee \{\mathrm{body}(r) : \mathrm{head}(r) = p\}$ for every atom $p$ (an empty disjunction is $\bot$). The *positive dependency graph* has an edge from $p$ to $q$ when some rule with head $p$ has $q \in \mathrm{pos}(r)$. A *loop* is a nonempty set $L$ of atoms such that for all $p, q \in L$ there is a path of length at least one from $p$ to $q$ all of whose vertices are in $L$. Its *loop formula* is

$$
\mathrm{LF}(L) = \bigvee_{p \in L} p \;\to\; \bigvee \{\mathrm{body}(r) : \mathrm{head}(r) \in L,\ \mathrm{pos}(r) \cap L = \emptyset\}.
$$

Then a set $M$ of atoms is an answer set of $P$ if and only if $M$ is a model of $\mathrm{Comp}(P) \cup \{\mathrm{LF}(L) : L \text{ a loop of } P\}$.

## Expansion

Every answer set is a supported model, hence a model of the completion, and satisfies every loop formula: each atom of an answer set has a non-circular derivation in the reduct, and the first rule of such a derivation that derives an atom of $L$ has no positive body atom in $L$. Conversely, let $M$ be a model of the completion and the loop formulas, and suppose the least model $\mathrm{lm}(P^M)$ of the reduct is a proper subset of $M$ (it is always a subset, since $M$ is a supported model). Let $U = M \setminus \mathrm{lm}(P^M)$ and consider the positive dependency graph restricted to $U$; take a sink strongly connected component $L$, one with no edge to $U \setminus L$. Every rule whose head is in $U$ and whose body is true in $M$ has a positive body atom in $U$, because otherwise all its positive atoms are in $\mathrm{lm}(P^M)$, its negative part is true in $M$, and its head would be in $\mathrm{lm}(P^M)$. If $L$ were a single atom without a self-loop, its supporting rule from the completion would therefore have a positive body atom in $U \setminus L$, contradicting that $L$ is a sink; so $L$ is a loop. Since $M$ satisfies $\bigvee L$ and $\mathrm{LF}(L)$, some rule with head in $L$ and no positive body atom in $L$ has its body true in $M$; it needs a positive body atom in $U$, hence in $U \setminus L$, again contradicting that $L$ is a sink. Hence $M$ is an answer set. The number of loops, and so of loop formulas, can be exponential in the size of $P$, so this is a logical characterization rather than a polynomial-size translation into propositional satisfiability.

Key unstated prerequisites needed before this node is ready for formalization:

- Gelfond–Lifschitz reducts and answer sets of normal programs.
- Clark's completion and supported models.
- Strongly connected components of the positive dependency graph restricted to unfounded atoms.

## Depends on

- [Answer set of a ground normal program](../ground-is-answer-set.md)

## Proof depends on

- [Answer set of a ground normal program](../ground-is-answer-set.md)
- [Gelfond–Lifschitz reduct of a ground normal program](../ground-reduct.md)

## Sources

- F. Lin and Y. Zhao, "ASSAT: computing answer sets of a logic program by SAT solvers", Artificial Intelligence 157(1–2) (2004), pp. 115–137, [doi:10.1016/j.artint.2004.04.004](https://doi.org/10.1016/j.artint.2004.04.004) (definition of loops and loop formulas and the theorem characterizing answer sets by completion plus loop formulas).
