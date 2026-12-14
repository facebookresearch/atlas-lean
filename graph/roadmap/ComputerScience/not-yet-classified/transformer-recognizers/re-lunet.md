# Feedforward ReLU network

A network from `𝕜^m` to `𝕜^k` is either an affine map
`x ↦ W x + b`, or an affine map `𝕜^m → 𝕜^l` followed by the coordinatewise ReLU `max · 0` and a
network from `𝕜^l` to `𝕜^k`.
