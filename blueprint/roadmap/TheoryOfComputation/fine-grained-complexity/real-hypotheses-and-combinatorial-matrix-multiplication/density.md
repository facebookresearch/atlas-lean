# Density of a Boolean matrix

For a Boolean matrix `B` on finite index
types, the density `δ = 𝔼[B]` is the `mean` of the 0-1 valued matrix
`fun x y => if B x y then 1 else 0`: the fraction of entries equal to `true`.
On nonempty finite types this is the fraction of `true` entries; on empty
types it is the junk value `0`.
