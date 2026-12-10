# Gap count from a gap state

The number of gaps of an alignment read from the left with the
kind of the previous column given by a gap state, as in the affine-gap score `affineScoreAux`: a
column pairing a letter with a gap opens a gap unless the previous column was a gap of the same
kind; a column with two letters, or with two gaps (which no valid alignment has), resets the
state.

## Sources

- L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306, section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1).
