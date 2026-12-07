# Two-step P-site offset estimate

Only the reads kept for the flanking length `FL`
(`Read.Retained`) enter it: `t5` and `t3` give temporary 5' and 3' offsets of the length of every
kept read of `reads`, `m5` and `m3` are modes of the read-level offsets `readOffsets FL reads t5`
and `readOffsets FL reads t3`, and, for the length `L` of every kept read, `c L` is a corrected
offset (`IsCorrectedOffset`) for the local maximum distances of the profile of length `L` at the
optimal extremity, the optimal offset, and the temporary offset of length `L` at the optimal
extremity.

## Sources

- F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the P-site position.
