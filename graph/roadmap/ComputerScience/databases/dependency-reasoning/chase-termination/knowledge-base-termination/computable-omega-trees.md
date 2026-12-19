# Computable ω-trees

An $\omega$-tree $T$ is a [prefix-closed set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Descriptive/Tree.lean#L32 "Descriptive.tree") of finite lists of natural numbers. A branch is a finite or infinite sequence whose every finite prefix lies in $T$. The tree is well founded when it has no infinite branch.

In the presentation used here, a machine represents $T$ by computing a [total computable function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Partrec.lean#L242 "Computable") on finite lists. Its value on $u$ is $0$ if $u\notin T$, $1$ if $u$ is a leaf of $T$ (it has no child in $T$), and $2$ if $u$ is a nonleaf node of $T$. A tree with such a machine is called *computable*. The presentation distinguishes leaves from nonleaves, not just members from nonmembers.

## Depends on

- [Computability on natural-number codes](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, Definition 35 and the paragraph before Lemma 36.
