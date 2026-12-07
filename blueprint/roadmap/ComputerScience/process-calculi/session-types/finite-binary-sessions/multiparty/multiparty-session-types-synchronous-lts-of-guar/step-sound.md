# Step sound

Projection soundness for global steps, for a given projection, up to regular-tree
equality. Let `G` be well-formed and step by `ℓ` to `G'`, and let `T` be a closed, guarded,
label-valid projection of `G` onto `r`. Then `G'` has a closed, guarded, label-valid
projection `T'` onto `r` such that: if `r` is the sender of `ℓ`, then `T` steps by the
sender's action to a type tree-equal to `T'`; if `r` is the receiver, then `T` steps by the
receiver's action to a type tree-equal to `T'`; for every other role, `T` and `T'` are
tree-equal.
