# Partitions by membership patterns

Given a sequence of subsets of a type, the membership family at stage zero consists of the whole space. At stage $n+1$ each previously obtained set is replaced by its intersection with the $n$th set and by its difference from that set.

## Idea

The successive choices record yes-or-no answers. An impossible pattern can yield the empty set, so this construction does not discard empty pieces automatically.

## Statements

- [Refining by successive membership tests](refining-by-successive-membership-tests.md) (`memPartition`)
