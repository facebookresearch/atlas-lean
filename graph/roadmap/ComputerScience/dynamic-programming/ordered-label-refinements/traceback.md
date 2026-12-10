# Traceback

For two lists of finite blocks, trace maximizing predecessors from `(i,j)`, preferring
north on ties. Emit every label of each visited intersection, with multiplicity, without
deduplicating. For in-bounds prefixes of pairwise disjoint blocks on each side, the result
contains no repeated ID and attains the weak optimum.
