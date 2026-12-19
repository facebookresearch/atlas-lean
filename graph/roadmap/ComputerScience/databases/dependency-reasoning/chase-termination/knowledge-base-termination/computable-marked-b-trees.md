# Computable marked bounded trees

A *bounded tree* (b-tree) is a [prefix-closed set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Descriptive/Tree.lean#L32 "Descriptive.tree") $T$ of finite lists of natural numbers for which there is a single $k\in\mathbb N$ such that every entry of every list in $T$ is at most $k$. A marking is a function $\mu:T\to\{0,1\}$.

A machine represents the marked tree $(T,\mu)$ by computing a [total computable function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Partrec.lean#L242 "Computable") on lists: it returns $0$ outside $T$, $1$ on a node with mark $1$, and $2$ on a node with mark $0$. A marked tree admitting such a machine is *computable*. It is *recurring* if some infinite branch has infinitely many prefixes marked $1$; it is *non-recurring* if every infinite branch has only finitely many such prefixes. A branch need not be computable.

## Depends on

- [Computability on natural-number codes](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, Definitions 35 and 37 and the paragraph before Lemma 38.
