# Normalize Weights Or Zero

For finite real weights `w`, return `w i / ∑ j, w j` at each coordinate. At nonzero
total mass this is `normalizeWeights`; at zero total mass return zero, not uniform weights.
