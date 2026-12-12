# Gene p-values

For a mixing law `ν`, site numbers `N : Fin m → ℕ` and read totals
`n : Fin m → ℕ` of `m` genes, `genePValues ν N n g = lowerTail (nullLaw ν (N g)) (n g)`: the
null probability of at most `n g` reads for a gene with `N g` sites.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, Eq. (7), with `≤` as in Materials and Methods.
