# Species matrices for the bounded-state algorithm

Take positive integers $n$ and $m$. Each character $c\in\{1,\ldots,m\}$ has a positive number $r_c$ of states, with alphabet $A_c=\{1,\ldots,r_c\}$. Write $r=\max_c r_c$.

A **species matrix** in the algorithm of Agarwala and Fernández-Baca is an $n\times m$ matrix with distinct rows forming a set $S\subseteq A_1\times\cdots\times A_m$. For each $c$, the function $s\mapsto s_c$ on $S$ gives the state of the species $s$ in column $c$. Its image must be all of $A_c$: every allowed state occurs in that column.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.2, pp. 61–62, input conventions and matrix form.
