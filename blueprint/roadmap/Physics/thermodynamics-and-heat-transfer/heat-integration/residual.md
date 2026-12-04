# Cascade residual

At boundary `k`, the top input `Q` plus the sum of the first `k`
intervals' sensible-heat surpluses `width i * (hotCapacityFlow i - coldCapacityFlow i)`.
The top boundary `0` has residual `Q`; the bottom boundary `Fin.last n` includes all intervals.
If there are no intervals these boundaries coincide. The formula also accepts signed inputs,
though only nonnegative inputs are eligible hot utilities.
