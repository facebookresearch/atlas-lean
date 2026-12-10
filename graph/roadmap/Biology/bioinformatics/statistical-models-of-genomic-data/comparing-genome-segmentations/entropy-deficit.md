# Entropy deficit of codon usage

**Entropy deficit of codon usage** (Hart and Martínez 2015, Section 2, Eq. (3)). Let `α` and
`β` be partitions of a finite set `s`, `q = (q_A)_{A ∈ α}` real weights on the atoms of `α` and
`r = (r_B)_{B ∈ β}` real weights on the atoms of `β`. For a finite set `A`, `N^β(A)` is the number
of atoms of `β` contained in `A` (`atomCount`). The uniform extension of `q` gives the atom `B` of
`β` the weight `r^M_B = ∑_{A ∈ α, B ⊆ A} q_A / N^β(A)`, the sum over the atoms `A` of `α` that
contain `B` (`uniformExtension`). The entropy deficit of `r` is
`Δ^q(β, r) = h(β, r^M) - h(β, r)`, where `h(β, p) = -∑_{B ∈ β} p_B * log p_B` is the Shannon
entropy in nats (`Chemistry.FiniteEnsembles.shannonEntropy`), with Mathlib's `Real.log`, so that
`0 * log 0 = 0`.

In the source, `s` is the set of sense codons, `α` groups them by the amino acid they encode, `q`
is the amino-acid distribution and `r` a distribution on the atoms of `β` that extends it; the
codon-usage statistic `Δ` is the case of the discrete partition of `s` into single codons.

## Sources

- A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial chromosomes according to synonymous codon usage", arXiv:1510.04180 (2015), Section 2.
