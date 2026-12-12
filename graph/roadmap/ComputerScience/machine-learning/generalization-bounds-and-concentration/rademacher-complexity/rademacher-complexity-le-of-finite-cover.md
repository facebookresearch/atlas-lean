# Single-scale bound, finite-cover form

If `V ⊆ A` is finite and every point of `A`
is within Euclidean distance `r` of `V`, while every point of `A` has Euclidean norm at
most `B`, with both the radius and the norm bound nonnegative, then the complexity is at
most `r / √n` plus `B` times the root of twice the log of the size of `V`, over `n`. The
radius must be nonnegative: the empty set has complexity zero and is vacuously covered,
and since the logarithm of zero is zero the empty case then holds.
