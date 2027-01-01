# Models of Clark's completion correspond to stable extensions under finite failure

Clark's completion semantics agrees with stable argumentation semantics for the framework in which each ground clause is one argument.

Let $P$ be a finite first-order normal logic program, let $M$ be a Herbrand interpretation, and let $C_M$ be the set of ground atoms not in $M$. For every clause with head $p(t_1,\ldots,t_n)$, replace the head's argument terms $t_i$ by fresh variables $x_i$ that do not occur in the clause, add the equations $x_i=t_i$, and existentially quantify the clause's original variables in the resulting conjunction with the body. If the resulting bodies for predicate $p$ are $E_1,\ldots,E_m$, its *completed definition* is

$$
\forall x_1\cdots x_n,\quad p(x_1,\ldots,x_n)\leftrightarrow E_1\vee\cdots\vee E_m.
$$

A predicate with no defining clause is completed by $\forall\vec x,\neg p(\vec x)$. Clark's completion $\operatorname{comp}(P)$ consists of these completed definitions together with Clark's equality theory. Herbrand interpretations read $=$ as syntactic identity, which satisfies Clark's equality theory.

**Theorem.** $M$ is a model of $\operatorname{comp}(P)$ if and only if there is a stable extension $E$ of $\mathrm{AF}_{\mathrm{ff}}(P)$ such that

$$
M\cup\neg C_M=\{\ell:(K,\ell)\in E\text{ for some }K\}.
$$

## Depends on

- [Logic programs as argumentation under negation as finite failure](arguments-from-logic-programs-under-finite-failure.md)
- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

- [Stable extensions: their characterization, and stable implies preferred](stable-extensions-are-preferred-extensions.md)

## Proof outline

Given a completion model $M$, take the arguments whose conclusions and bodies are true in $M$, together with the singleton negative arguments for atoms outside $M$. An argument lies in this set exactly when it is not attacked by the set, so it is stable. Conversely, stability supplies a true ground clause body for every atom in $M$ and makes every body for an atom outside $M$ false, which is exactly the completion condition.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.2, Theorem 55 and its proof, pp. 345–346, and Appendix C, pp. 354–355 (the first-order Clark completion, taken from Lloyd [37]; Clark's equality theory is named, not stated).
- K. R. Apt and R. N. Bol, "Logic programming and negation: a survey", *Journal of Logic Programming* 19–20 (1994), 9–71; read in the [authors' version](https://personal.utdallas.edu/~gupta/courses/acl/2021/other-papers/Negation-JLP-survey.pdf), whose page numbers differ from the journal's: §4.1, definition of completion, p. 16.
