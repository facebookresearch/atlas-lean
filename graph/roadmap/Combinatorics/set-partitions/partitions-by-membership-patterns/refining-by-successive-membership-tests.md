# Refining by successive membership tests

Given a sequence $f(0),f(1),\dots$ of subsets of a type $X$, the membership family at stage $0$ is $\{X\}$, consisting of the whole space. At stage $n+1$ it collects $U\cap f(n)$ and $U\setminus f(n)$ for each member $U$ of the stage-$n$ family. Each stage is a set of subsets, so empty pieces are kept, but repeated empty pieces occur only once; in particular, if $X$ is empty, every stage is $\{\emptyset\}$, not the empty family.

Source: Mathlib, [`memPartition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/MemPartition.lean#L42 "memPartition").
