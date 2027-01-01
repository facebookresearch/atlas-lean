# Step-indexed safety and weak triples

For concurrent PTR, an assertion is a predicate on heaps. Write $(P\ast R)(h)$ when
$h=h_1\uplus h_2$ for heaps satisfying $P(h_1)$ and $R(h_2)$ respectively. Each disjoint union
in an equality requires pairwise disjoint domains. Fix a shared heap invariant $J$ (an assertion)
and a postcondition $Q$ mapping each result value to an assertion.

Define $\mathrm{Safe}^J_n(c,h,Q)$ for a command $c$, its private heap $h$ and a natural number $n$.
At index zero it always holds. At index $n+1$:

- For a final command with result $v$ it holds exactly when $Q(v)(h)$ holds.
- Otherwise it holds exactly when the following requirements hold for every shared heap $j$ and
  frame $f$ such that $J(j)$ holds and $H=h\uplus j\uplus f$ is defined. There is no error
  $c/H\to\mathrm{err}$. For each step $c/H\to c'/H'$ there are heaps $h',j'$ such that

    $$H'=h'\uplus j'\uplus f,\qquad J(j'),\qquad \mathrm{Safe}^J_n(c',h',Q).$$

For a precondition $P$ (an assertion), the weak triple $J\models\{P\}\,c\,\{Q\}$ means that
$\mathrm{Safe}^J_n(c,h,Q)$ holds for every $n$ and every $h$ satisfying $P$. It does not require termination.

## Depends on

- [Reductions and errors of concurrent PTR](commands.md)
- [Separation algebras](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/separation-algebras.md) (separating conjunction on heaps)

## Proof depends on

None.

## Sources

- X. Leroy, [*Program logics*, lecture 3, *Pointers and data structures: separation logic*](https://xavierleroy.org/CdF/2020-2021/3.pdf),
  Collège de France, 18 March 2021, slides 27–29 (assertions, separating conjunction and postconditions).
- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 48–51 (three heap parts, both index cases and weak validity).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy, §3, Definitions 3.1–3.2 (quantification over shared and frame heaps,
  preservation of the frame and quantification over indices in the stack-based version with terminal
  command `skip`). Journal edition: *Electronic Notes in Theoretical Computer Science* 276 (2011) (not read; unverified).
