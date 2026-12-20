# Partitions by membership patterns

Given a sequence $f(0),f(1),\dots$ of subsets of a type $X$, the membership family at stage $0$ is $\{X\}$, consisting of the whole space. At stage $n+1$ it collects $U\cap f(n)$ and $U\setminus f(n)$ for each member $U$ of the stage-$n$ family. Each stage is a set of subsets, so empty pieces are kept, but repeated empty pieces occur only once; in particular, if $X$ is empty, every stage is $\{\emptyset\}$, not the empty family.

## Idea

The successive choices record yes-or-no answers. An impossible pattern can yield the empty set, so this construction does not discard empty pieces automatically.

## Statements

- [Refining by successive membership tests](refining-by-successive-membership-tests.md) (`memPartition`)
