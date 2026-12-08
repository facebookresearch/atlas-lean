# Run Start Positions Aux

Start positions of the runs of a run-length encoding `E = [(c₁, n₁), …, (c_k, n_k)]`,
counted from the offset `s`: `runStartPositionsAux E s = [s, s + n₁, …, s + n₁ + ⋯ + n_{k-1}]`,
the prefix sums of the run lengths shifted by `s`.
