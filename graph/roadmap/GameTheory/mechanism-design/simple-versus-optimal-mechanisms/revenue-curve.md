# Raw quantile revenue curve

`revenueCurve μ q = q * quantilePrice μ q`: the specified
sale probability `q` times the price of quantile `q`, with no interpolation. It uses `q`, not
the acceptance probability of that price, which can be larger when the price is an atom.
