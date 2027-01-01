# Framing a single step of a safe command

Let $c$ be a nonfinal concurrent PTR command, $n$ a natural number, $Q$ a postcondition and $J$ a
shared heap invariant. Let $h_1,h_2,j,f$ be pairwise disjoint heaps. Suppose $J(j)$ and
$\mathrm{Safe}^J_{n+1}(c,h_1,Q)$, and put

$$H=(h_1\uplus h_2)\uplus j\uplus f.$$

Then $c/H$ cannot signal an error. For every reduction $c/H\to c'/H'$ there are heaps $h_1',j'$
with $h_1',h_2,j',f$ pairwise disjoint such that

$$H'=(h_1'\uplus h_2)\uplus j'\uplus f,\qquad J(j'),\qquad \mathrm{Safe}^J_n(c',h_1',Q).$$

The frame for $c$ is $h_2\uplus f$. The conclusion concerns the step on $H$; it does not require a
matching step on $h_1\uplus j$.

## Depends on

- [Reductions and errors of concurrent PTR](commands.md)
- [Step-indexed safety and weak triples](safety.md)

## Proof depends on

- [Separation algebras](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/separation-algebras.md) (associativity and commutativity of disjoint union)

## Sources

- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 51 and 53 (exclusion of errors and successor decomposition
  with the extra private heap in the frame, for both the frame and parallel rules).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy, §3, p. 7 (distinction from simulation on a smaller heap), and §4,
  proofs of Lemmas 4.9 and 4.10, cases (ii)–(iii) (the same frame grouping for commands with a stack).
  Journal edition: *Electronic Notes in Theoretical Computer Science* 276 (2011) (not read; unverified).
