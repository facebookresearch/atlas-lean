# Capped per-site success probability

For an inverse fitness `x : ℝ`,
`siteSuccessProb x = (max x 1)⁻¹`, the success probability `1 / x` of the geometric read count at
a TA site with the inverse fitness capped below at `1`. The cap is the derived correction
described in the module docstring.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, Eqs. (1)–(2), with the cap derived here.
