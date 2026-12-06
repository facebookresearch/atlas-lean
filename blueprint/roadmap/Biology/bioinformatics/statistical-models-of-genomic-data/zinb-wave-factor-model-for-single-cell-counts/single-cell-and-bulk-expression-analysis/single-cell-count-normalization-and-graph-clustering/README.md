# Single-cell count normalization and graph clustering

The two transformations that stand between a single-cell count matrix and every downstream analysis: global scaling of counts by a per-cell size factor followed by the logarithm, and modularity-based community detection on a nearest-neighbour graph of the resulting profiles.

- [Size-factor scaling and the log(x+1) transform of single-cell counts](size-factor-scaling-and-log-transform.md)
- [Global scaling keeps the zero pattern](normalize-eq-zero-iff.md)
- [The log transform keeps the zero pattern](log-transform-normalize-eq-zero-iff.md)
- [Differences of log-transformed values are log ratios](log-transform-normalize-sub.md)
- [Distances in the transformed space measure fold changes](dist-log-transform-normalize.md)
- [The offset keeps the transform finite at zero](continuous-on-log-add-one-and-tendsto-lo.md)
- [Count-depth size factors are positive on cells of positive depth](count-depth-size-factor-pos-iff.md)
- [Count-depth scaling gives counts per `K`](sum-normalize-count-depth-size-factor.md)
- [The median depth is positive](median-depth-pos.md)
- [The 5% filter](mem-retained-genes-iff.md)
- [Filtered size factors are positive on cells of positive retained depth](filtered-size-factor-pos-iff.md)
- [Pooling-based estimation recovers the biases from expected counts while fewer than half the genes are differentially expressed](pool-fits-expected.md)
- [Modularity of a partition of a nearest-neighbour cell graph](modularity-of-a-cell-neighbourhood-graph.md)
