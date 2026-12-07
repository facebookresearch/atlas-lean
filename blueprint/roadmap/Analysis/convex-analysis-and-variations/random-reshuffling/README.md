# Random reshuffling

Random reshuffling takes component gradient steps in a freshly sampled,
uniform order in each epoch. The reference prefix uses that same order but
freezes the component gradients at a minimizer of the finite-sum objective.

The labels visited in a prefix of length $k$ form a uniform $k$-subset:
every such subset is the prefix set of exactly $k!(N-k)!$ permutations of
the $N$ labels. The sampling identities below apply to this prefix even
when distinct labels have the same vector value.

- [Order prefix](order-prefix.md)
- [Conditional law of the next reshuffling order](epoch-iteration.md)
- [Random reshuffling epoch iteration](reshuffling-epoch-iteration.md)
- [Random reshuffling reference prefix at a minimizer](reference-prefix-at-minimizer.md)
- [Mean of a vector sample without replacement](vector-sample-mean-without-replacement.md)
- [Mean-square error of a vector sample mean without replacement](vector-sample-mean-square-error-without-replacement.md)
- [Objective in a reshuffling run](random-reshuffling-objective.md)
- [Empty prefix of a prescribed epoch](random-reshuffling-epoch-zero.md)
- [Component gradient step in a prescribed epoch](random-reshuffling-epoch-succ.md)
- [Coordinate form of the step with a known derivative](random-reshuffling-epoch-succ-apply.md)
- [Mass of a prescribed reshuffling outcome](random-reshuffling-law-apply.md)
