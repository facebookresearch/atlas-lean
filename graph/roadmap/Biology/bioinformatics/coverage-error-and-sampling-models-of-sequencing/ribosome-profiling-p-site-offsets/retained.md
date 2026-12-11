# Reads kept by the flanking length

For a flanking length `FL`, a read is kept for the
estimate when its 5' end is at position `-FL` or upstream and its 3' end is at position `FL - 1` or
downstream; the other reads are discarded from it. A read of length `L` is kept exactly when its 5'
end lies in `window5 L FL` (`retained_iff_mem_window5`), or equivalently its 3' end in
`window3 L FL` (`retained_iff_mem_window3`).

## Sources

- F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the P-site position.
