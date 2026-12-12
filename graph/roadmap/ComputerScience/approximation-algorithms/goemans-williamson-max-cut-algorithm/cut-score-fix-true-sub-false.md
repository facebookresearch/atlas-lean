# Cut Score fix true sub false

Fixing `v` to `true` rather than `false` changes the conditional expected cut weight by the
weight to the neighbors fixed to `false` minus the weight to those fixed to `true`: edges to free
neighbors count one half either way, and edges away from `v` do not change.
