# Logic programs as argumentation under negation as possibly infinite failure

A normal logic program generates arguments whose assumptions are the negative literals needed by finite derivations. This construction treats failure to derive an atom, whether the search is finite or infinite, as support for its negation.

**Programs and supports.** Let $P$ be a finite first-order normal logic program, and let $G_P$ be its set of ground instances over the Herbrand universe. For a finite set $K$ of ground negative literals, a ground atom $k$ is a *defeasible consequence* of $P,K$ if there is a finite sequence of ground atoms ending in $k$ such that each member is either a fact of $G_P$, or is the head of a clause of $G_P$ whose positive body atoms occur earlier in the sequence and whose negative body literals belong to $K$. Then $K$ is a *support* for $k$; it need not be inclusion-minimal.

**Argumentation framework.** Write $h^*$ for the complementary literal of a ground literal $h$. The argumentation framework for negation as possibly infinite failure is

$$
\mathrm{AF}_{\mathrm{pif}}(P)=(\mathrm{AR}_{\mathrm{pif}},\mathit{attacks}),
$$

where

$$
\mathrm{AR}_{\mathrm{pif}}
 = \{(K,k):K\text{ supports }k\}
   \cup \{(\{\neg k\},\neg k):k\text{ is a ground atom}\},
$$

and $(K,h)$ attacks $(K',h')$ exactly when $h^*\in K'$. The argument $(\{\neg k\},\neg k)$ expresses that $k$ is concluded false when no acceptable argument supports it. [The argumentation semantics can still be incomputable](argumentation-semantics-of-logic-programs-are-incomputable.md): the argument set need not be decidable even though each individual support and its witnessing derivation are finite.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Answer sets of normal programs with function symbols](../../databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/answer-sets-of-normal-programs.md)

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, pp. 343–344: negation as possibly infinite failure, finite defeasible derivations and supports, the definition of $\mathrm{AF}_{\mathrm{pif}}(P)$, and Remark 48.
