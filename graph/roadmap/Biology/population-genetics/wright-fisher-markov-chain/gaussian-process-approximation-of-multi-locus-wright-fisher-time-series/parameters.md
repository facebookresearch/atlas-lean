# Parameters

Model parameters for `L` loci: an effective population size `effectiveSize : ℕ`, a selection
coefficient `selection`, a dominance coefficient `dominance`, and `recombination : Fin (L - 1) →
ℝ`, whose entry `j` is the recombination fraction between loci `j` and `j + 1`.
