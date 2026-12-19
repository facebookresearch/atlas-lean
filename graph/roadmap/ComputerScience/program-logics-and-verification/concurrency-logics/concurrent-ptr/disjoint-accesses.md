# Disjoint heaps exclude an immediate race

Let $c_1,c_2$ be concurrent PTR commands and $h_1,h_2$ heaps with disjoint domains. Suppose that
for each $i\in\{1,2\}$, $c_i/h_i$ cannot signal an error in one step. Then their immediate access
sets satisfy

$$A(c_1)\cap A(c_2)=\varnothing.$$

Thus the race rule cannot signal an error at $(c_1\parallel c_2)/(h_1\uplus h_2)$. The hypotheses
concern errors on the individual heaps, not just errors on their union.

## Depends on

- [Reductions and errors of concurrent PTR](commands.md)

## Proof depends on

- For a command $c$ and heap $h$, if $c/h$ cannot signal an error then $A(c)\subseteq\mathrm{dom}(h)$.

## Sources

- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 16–17 (immediate access sets, inclusion in the heap domain
  and disjointness) and 54 (empty access set for atomic blocks).
