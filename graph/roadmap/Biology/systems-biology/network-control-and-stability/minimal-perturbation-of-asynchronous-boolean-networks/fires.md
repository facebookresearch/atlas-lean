# Fires

Local transition `t` for regulation `f` fires from marking `m` to `m'` under
perturbation `P` exactly when `ValidTransition f t` holds, every place in its postset
agrees with any level fixed for that gene by `P`, and `m` supplies at least the preset
tokens at every place. The resulting marking `m'` subtracts the preset from `m` and
adds the postset place by place.
