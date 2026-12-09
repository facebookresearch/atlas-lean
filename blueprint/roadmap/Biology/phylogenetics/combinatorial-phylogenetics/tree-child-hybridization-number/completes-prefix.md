# Completes Prefix

`S` completes the prefix `P`: `P` is a prefix of the pairs of `S`, and `S` is a tree-child
cherry picking sequence for the trees (`IsTreeChildSequence`): its final singleton entry and
the entries of its pairs are taxa below `n`, the two entries of each pair differ, no pair's
second entry is the first entry of an earlier pair, and picking its pairs in order reduces
every tree to the single leaf given by its final singleton entry. The tree-child condition is
tested on the entire sequence, including the prefix/suffix boundary.
