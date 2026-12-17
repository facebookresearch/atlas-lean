# Posterior rate initial Size volume

Let `p` be any joint law of fraction draws, with `cᵢ(ω) > 0` for every draw and visit,
counts `Aᵢ > 0`, and common volume `V > 0`. Write `Nᵢ = cᵢ(ω)*Aᵢ`, `r = logLinearRate t N`
and `rᵥ = logLinearRate t (V*N)`. For any chosen visit `j = first`, pushing `p` forward by
`(rᵥ, V*Nⱼ * exp (-rᵥ*tⱼ))` gives the same joint law as by `(r, V*(Nⱼ * exp (-r*tⱼ)))`.
No independence, time order or distinctness is required. To interpret the rate as identified
and extrapolate from the earliest visit to treatment start, use two distinct times and choose
that visit as `first`, measuring time from treatment start.
