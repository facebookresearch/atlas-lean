# Mean Heading

The circular mean heading: the argument of the sum of unit heading vectors. For `R ≥ 0` the
particle is its own neighbor, so dividing by the neighborhood size leaves the direction unchanged;
for `R < 0` there are no neighbors. We totalize exact cancellation and empty sums by using the
library convention `Complex.arg 0 = 0`.
