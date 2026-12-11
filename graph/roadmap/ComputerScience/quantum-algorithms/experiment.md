# Finite experiment of the variational quantum eigensolver

Start with empty history and mass
one. For each supplied batch `x`, use `θ₀` if the history is empty and otherwise apply `update`
to the history. Append the parameter and sampled energy, and multiply the mass by `batchMass` at
that parameter. Return the history and the mass of this particular sequence of batches.
