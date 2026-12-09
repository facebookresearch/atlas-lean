# Fractional copy number of a copy-number mixture

The fractional copy number of segment
`s` in sample `p` is `∑ i, (a s i + b s i) * (u p).weights i`: the total copy number
`a s i + b s i` of `s` in clone `i`, times the proportion `(u p).weights i` of clone `i` in
sample `p`, summed over the clones.

## Sources

- S. Zaccaria and B. J. Raphael (2020), Methods, section "HATCHet algorithm", and Supplementary Method 1, Supplementary Equation 5.
