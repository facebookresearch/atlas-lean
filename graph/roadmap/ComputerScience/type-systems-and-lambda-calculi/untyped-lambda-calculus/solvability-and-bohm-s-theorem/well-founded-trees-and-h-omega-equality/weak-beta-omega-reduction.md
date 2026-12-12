# Weak βΩ-reduction

In weak βΩ-reduction, the redex being contracted must be closed, even when it occurs inside a larger
context. One step replaces an occurrence of either of the following left sides by its right side:

- $(\lambda x.U)V \longrightarrow U[V/x]$ if the redex $(\lambda x.U)V$ is closed;
- $M\longrightarrow\Omega$ if $M$ is closed, unsolvable and not syntactically $\Omega$, where $\Omega=(\lambda x.xx)(\lambda x.xx)$.

Write $\to_{w\beta\Omega}^{*}$ for zero or more such steps. In contrast, ordinary βΩ-reduction allows
β-contraction and the contraction of an unsolvable term other than $\Omega$ to $\Omega$ without the
closed-redex restriction. A βΩ-normal form admits no such ordinary step.

## Depends on

- [β-reduction](../../beta-reduction-and-confluence/beta-reduction.md)
- [Head normal forms and solvable terms](../head-normal-forms-and-solvable-terms.md)
- [Omega](../../../../programming-language-semantics/omega-and-normalization-examples/omega-2.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §2, p. 2 (ordinary βΩ-reduction), and §4, p. 4 (weak contractions and their closure under contexts).
