# Refining by successive membership tests

Given a sequence of subsets of a type, the membership family at stage zero consists of the whole space. At stage $n+1$ each previously obtained set is replaced by its intersection with the $n$th set and by its difference from that set.

Source: Mathlib, [`memPartition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/MemPartition.lean#L42 "memPartition").
