# Finite-sample and sector guarantees for VQE

For a real-weighted Pauli Hamiltonian, VQE
prepares parametrized circuit states, measures each term in an eigenbasis on independent copies,
combines the sample means and updates the parameters with a classical optimizer. After any
positive finite number of batches it returns the best sampled estimate and its parameters. The
exact energy equals the conjugated expectation and the weighted sum of Pauli expectations, and
is bounded below by the full Hamiltonian's smallest eigenvalue. Selecting the best observation
does not give an upper bound, as witnessed by a positive-probability experiment below the
smallest eigenvalue.

For any invariant sector containing a unit vector, its minimum energy bounds the energy of every
prepared state when all prepared states lie in the sector. An electron-number reference and an
ansatz commuting with the number observable suffice. Expressing the restricted Hamiltonian in
orthonormal sector coordinates gives that same minimum. Without sector confinement the full-matrix
bound applies, and its minimum can occur outside the chosen sector.

Positive shot counts and a positive stopping count express actual finite sampling and a nonempty set
of observations, not optimizer convergence. `circuit` is the unitary denotation of the parametrized
circuit; no specific gate set or optimization routine is prescribed. Hermiticity is a certificate
for the real-weighted Pauli expansion. Returning the first minimum of the history on ties is a
convention of this model.

## Sources

- A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*, Nature Communications 5 (2014), 4213, main text and Fig. 1, https://doi.org/10.1038/ncomms5213; Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chemical Reviews 119 (2019), 10856–10915, Section 5.1, steps 1–4 (arXiv:1812.09976v2), https://doi.org/10.1021/acs.chemrev.8b00803.
