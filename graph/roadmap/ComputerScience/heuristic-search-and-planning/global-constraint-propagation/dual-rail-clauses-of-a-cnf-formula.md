# Dual-rail clauses of a CNF formula

Let $V$ be a finite set of Boolean variables, let $W \subseteq V$ be a set of *inputs*, and let $F$ be a [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md) over $V$, read as a finite set of clauses, each a finite set of literals. Write $\bar\ell$ for the complement of a literal $\ell$. Take one new variable $d_\ell$ for each literal $\ell$ over $V$, so two for each variable $p$, namely $d_p$ and $d_{\neg p}$, and one more new variable $z$, the *output*.

The **dual-rail clauses** of $F$ with inputs $W$ are the following clauses, over the variables of $W$ and the new variables:

1. $\neg p \vee d_p$ and $p \vee d_{\neg p}$ for each input $p \in W$;
2. $d_\ell \vee \bigvee_{\ell' \in c,\ \ell' \ne \ell} \neg d_{\overline{\ell'}}$ for each clause $c \in F$ and each literal $\ell \in c$;
3. $\neg d_p \vee \neg d_{\neg p} \vee \neg z$ for each variable $p \in V$.

The variable $d_\ell$ stands for "$\ell$ has been derived". The clauses of the first kind copy the values of the inputs. One of the second kind is a step of unit propagation on $c$: once the complements of the other literals of $c$ are derived, so is $\ell$. One of the third kind makes $z$ false once both literals of $p$ are derived.

## Depends on

- [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Theorem 1, proof of the forward direction, (3)–(5) and footnote 2, p. 3, for clauses with three literals. There the first kind, (3), is written for every variable, not only for the inputs.
- P. Kučera and P. Savický, "Bounds on the size of PC and URC formulas", *Journal of Artificial Intelligence Research* 69 (2020), 1395–1420, [https://doi.org/10.1613/jair.1.12006](https://doi.org/10.1613/jair.1.12006), numbering of arXiv:2001.00819v3: §2.2, (5) and (6), p. 5, the second kind for clauses of any length. Their consistency clauses are those of the third kind without $z$.
