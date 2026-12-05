# Kronecker product over a finite set of indices

For `H : Finset V` and matrices
`X v : Matrix α β ℝ`, the entry `(a, h)` for `a : H → α`, `h : H → β` is
`∏ v : H, X v (a v) (h v)`, the Kronecker product `⊗_{v ∈ H} X v` with rows and columns indexed
by tuples.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1, Algorithm 1, line 6, and Appendix C.3, Lemma 4.
