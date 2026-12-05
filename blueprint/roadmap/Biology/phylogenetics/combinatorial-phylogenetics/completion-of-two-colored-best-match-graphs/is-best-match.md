# Is Best Match

`IsBestMatch G Anc σ x y`: the leaf `y` is a best match of the leaf `x` for the
ancestor relation `Anc`: `σ y ≠ σ x`, and the last common ancestor of `x` and `y` lies
below-or-equal that of `x` and `y'` for every leaf `y'` of the same color as `y`. The last
common ancestors are witnessed existentially, which is equivalent to the source's
formulation since they exist uniquely in a rooted tree.
