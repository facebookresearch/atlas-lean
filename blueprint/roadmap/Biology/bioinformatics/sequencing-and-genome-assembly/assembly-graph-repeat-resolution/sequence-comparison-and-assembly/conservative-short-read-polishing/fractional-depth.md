# Fractional Depth

The fractional depth at `x`: the sum, over all reads and their reported alignments, of the
alignments' depth contributions, so each alignment that keeps an observation at `x` after
trimming contributes `1 / n`, where `n` counts all reported alignments of its read, including
those not covering `x`.
