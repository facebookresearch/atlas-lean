# Insurance reserve with investment in a drifted Brownian stock

The invested reserve is `R(t, x) + a * ∫₀ᵗ K(s) ds + b * ∫₀ᵗ K(s) dW(s)`,
using `localBrownianIntegral` for the Brownian integral.
