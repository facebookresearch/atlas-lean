# Kept reads have their 3' ends in the 3' window

A read is kept for the flanking length `FL`
exactly when its 3' end lies in the 3' window `[FL - 1, L - FL - 1]` of its length `L`.

## Sources

- The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the P-site position.
