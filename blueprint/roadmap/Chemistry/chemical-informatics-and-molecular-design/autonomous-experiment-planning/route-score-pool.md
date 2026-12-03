# Route Score pool

Pooling disjoint batches of positive outputs `x` and `y` gives the output-weighted
average of their scores, with weights `x / (x + y)` and `y / (x + y)`. No sign assumptions on
step data are needed for this identity.
