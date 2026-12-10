# WINNOW1 system

For a dimension `n`, real parameters `α` and `θ`, and a Boolean `tie`, the system assigns real
coordinate weights after each history of labelled Boolean vectors of length `n` and predicts a
Boolean label for the next vector. The weights start at 1 and are nonnegative after every history.
The prediction is true when the active weight sum exceeds θ, false when it is below θ, and tie when
it equals θ. A correct prediction leaves every weight unchanged. After a false negative, multiply
each active weight by α; after a false positive, set each active weight to 0. Inactive weights do
not change.
