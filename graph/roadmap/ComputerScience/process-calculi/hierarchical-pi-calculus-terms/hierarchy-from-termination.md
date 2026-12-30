# Terminating π-terms are hierarchical

Every terminating plain π-term $P$ is [hierarchical](hierarchical.md)
in the sense of Definition 7 (D'Osualdo and Ong, Lemma 1).

More precisely, let $h$ be the height of its [computation tree](finite-computation-tree-of-a-terminating-term.md)
and use the [restriction counts](lifting-a-reduction-through-type-erasure.md)
$k(P)$ and $m(P)$. A witnessing forest $\mathcal T$ can be a single chain
with labels $0,\ldots,d-1$ in increasing ancestor order, where

$$
d=\max\{1,k(P)+2h\,m(P)\}.
$$

Take $A_0$ to be $P$ with the active restrictions numbered consecutively
from zero in a left-to-right preorder traversal and all other restrictions
labeled zero. Thus $\operatorname{erase}(A_0)=P$.

There is a single choice function defined on every annotation $A$ over
this chain and every plain reduction $\operatorname{erase}(A)\to Q$. It selects a step
$A\to B$ with $\operatorname{erase}(B)\equiv Q$ under structural congruence,
preserving the labels of surviving active restrictions and assigning labels
to the newly active ones. Every annotation reachable by finitely many
chosen steps from $A_0$, including $A_0$ itself, has pairwise distinct active
labels and is $\mathcal T$-compatible. That is, some congruent representative
has strictly increasing labels along every path of nested active restrictions.

## Depends on

- [Plain π-terms](term.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)
- [Reduction](reduces.md)
- [Structural congruence](cong.md)
- [Annotated π-terms](proc.md)
- [Type erasure](erase.md)
- [Re-annotation of active restrictions](reannot.md)
- [A forest of base types](hierarchy.md)
- [Strict ancestor order](lt.md)
- [Compatibility with a forest of base types](tcompatible.md)
- [Hierarchical terms](hierarchical.md)
- [Finite computation tree of a terminating π-term](finite-computation-tree-of-a-terminating-term.md)
- [Lifting a π-reduction through type erasure](lifting-a-reduction-through-type-erasure.md)

## Proof depends on

- [Increasing nested restrictions](increasing-from.md)
- [Lifting free variables](lift.md)
- [Swapping variables](swap.md)

## Expansion

Verify the label bound at each reachable annotation and compatibility at
the root and after each step. Check that one choice works for each source
annotation and plain transition even if the source is reached by several
histories. Extend the choices to all other annotations, including ones
with repeated labels. Use the target convention of [Definition 7](hierarchical.md)
throughout.

## Sources

The explicit chain bound and the construction of the total choice function
are derived here. The following credit concerns the implication and the
conventions it uses.

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, Definitions 1 and 2, pp. 5–7 (congruence and reduction), and §3, Definitions 5–7, pp. 11–12 (annotation and hierarchy), Lemma 1 and its proof, p. 13 (implication, quotient tree and order on names).
