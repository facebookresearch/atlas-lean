# Logarithmic Eluder dimension bound for bounded linear classes

For functions represented by
inner products in `d` dimensions, with Euclidean feature norms at most `L` and parameter norms at
most `S`, the Eluder dimension is finite at every positive tolerance `ε` and is
$O(d\log(1/\varepsilon))$ as `ε` tends to zero from above. The implied constant may depend on `L`
and `S`, but is uniform in the action type, dimension, feature map and function class. The eventual
neighborhood may depend on these data. Finiteness is stated separately so that `ENat.toNat` cannot
hide infinite dimension.

## Sources

- D. Russo and B. Van Roy, *Learning to Optimize via Posterior Sampling*, Mathematics of Operations Research 39 (2014), arXiv:1301.2609, for dependence, Eluder dimension and the bounded linear-model example.
- C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL Problems, and Sample-Efficient Algorithms*, NeurIPS (2021), arXiv:2102.00815, §2.2, for independence and Eluder dimension.
