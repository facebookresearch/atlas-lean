# Logic programs as argumentation under negation as finite failure

Under negation as finite failure, each ground clause itself supplies an argument. Unlike the possibly-infinite-failure construction, this gives a computable set of arguments.

Let $P$ be a finite first-order normal logic program. For a ground clause $C\in G_P$, write $\mathrm{head}(C)$ for its head and $\mathrm{body}(C)$ for its finite set of body literals. Define

$$
\mathrm{AR}_{\mathrm{ff}}
 = \{(\mathrm{body}(C),\mathrm{head}(C)):C\in G_P\}
   \cup \{(\{\neg k\},\neg k):k\text{ is a ground atom}\}.
$$

As before, $(K,h)$ attacks $(K',h')$ exactly when $h^*\in K'$. Write $\mathrm{AF}_{\mathrm{ff}}(P)$ for this framework. Its arguments are computable from the ground clauses of $P$; semantically, the construction reads a negative literal as failure of every matching ground clause.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Logic programs as argumentation under negation as possibly infinite failure](arguments-from-logic-programs-under-possibly-infinite-failure.md)

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.2, pp. 345–346: the definition of $\mathrm{AF}_{\mathrm{ff}}(P)$, Remark 53 and Lemma 54.
