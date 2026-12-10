# Cell Posterior

The Bayes update of the reach weights on the cell `c`: the cell-indicator-weighted reach of
each occurrence divided by `cellReach`. It sums to `1` when `cellReach` is positive
(`isBeliefAt_cellPosterior`) and is the zero function when `cellReach` is zero.
