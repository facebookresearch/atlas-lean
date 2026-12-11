# Reassignment data for multi-mapped fragments

Fragments `f_i` are indexed by a type `ι`
and transcripts `t_j` by a type `κ`, which contains the category `t_0` of unannotated sequence.
The fields are:

* `q i j`, the mapping quality `q_ij = Pr(f_i | G_i = t_j)`, with `q i j ≥ 0`;
* `aligned i`, the finite set of transcripts that `f_i` aligns to, with `q i j = 0` for
  `j ∉ aligned i`;
* `a j` and `b j`, the pseudo-counts of the priors on `π` and `θ`, with `a j ≥ 0` and `b j ≥ 0`.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (the transcripts `T`, the mapping qualities `q_i`) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`, `b_j`).
