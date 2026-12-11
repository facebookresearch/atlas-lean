# Amount and saturation of a legal push

On a natural-capacity network on `Fin n`
with integer arc entries and natural heights, if a push from `u` to `v` is legal, its amount
is the minimum of the net inflow at `u` and the combined residual capacity to `v`. Its
saturation flag is true exactly when that amount equals the combined residual capacity.
