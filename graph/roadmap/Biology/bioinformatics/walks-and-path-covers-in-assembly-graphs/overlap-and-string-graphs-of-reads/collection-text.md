# Text of a read collection

The reads `r₁, …, rₙ` written as `⊥ r₁ ⊥ r₂ ⋯ ⊥ rₙ ⊥` over
`WithBot σ`: every read is preceded and followed by the separator `⊥`, which is smaller than every
letter. The FM-index of the collection is the Burrows–Wheeler transform `bwt (collectionText rs)`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (reads terminated by the sentinel `$`, the smallest character, and the BWT of the reads).
