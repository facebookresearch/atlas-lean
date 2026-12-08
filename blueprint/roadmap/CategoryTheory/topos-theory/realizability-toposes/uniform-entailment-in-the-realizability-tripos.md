# Uniform entailment in the realizability tripos

A predicate on an index set assigns a set of realizers to each index. Entailment is uniform: a single realizer has to convert evidence at every index, not a separate program for each one.

Fix a partial combinatory algebra $A$ and a set $I$. A predicate is a family $p:I\to\mathcal P(A)$. Write $p\vdash_I q$ when some $e\in A$ has the following property: for every $i\in I$ and $a\in p(i)$, the partial application $e\cdot a$ is defined and belongs to $q(i)$. Identity and composition in the algebra make this relation a preorder. The poset presentation identifies $p$ and $q$ when each entails the other. A function $f:J\to I$ reindexes predicates by composition, $f^*p=p\circ f$; the same realizer proves $f^*p\vdash_J f^*q$. This describes the indexed entailment of the realizability tripos, not an assertion that arbitrary sets of indices admit an effective enumeration.

The allowance of an empty set of realizers is essential: if $p(i)$ is empty the implication imposes no condition at $i$, whereas a nonempty $p(i)$ and empty $q(i)$ rule out entailment. In contrast, the realizer sets assigned to elements of an assembly are inhabited.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/programming-languages/abstract-machines-and-rewriting/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)

## Proof depends on

None.

## Sources

- Andrew M. Pitts, [Tripos theory in retrospect](https://www.cl.cam.ac.uk/~amp12/papers/tritr/tritr.pdf), *Mathematical Structures in Computer Science* 12 (2002), 265–279, Example 2.3 (realizability hyperdoctrines; pp. 3–4 of the author's copy, where the partial combinatory algebra is the classical one with Kleene equality) and the discussion of canonically presented triposes.
