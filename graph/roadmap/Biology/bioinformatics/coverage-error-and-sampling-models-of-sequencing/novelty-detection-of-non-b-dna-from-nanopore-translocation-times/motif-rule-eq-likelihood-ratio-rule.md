# The motif rule is a likelihood-ratio rule

If `p(y = 0, s = 0) = P.labelProb 0 0 > 0`,
then for every weight `ω`, `P.motifRule ω` equals
`likelihoodRatioRule P.bDNADens P.motifWindowDens ω`: it is `1` exactly where
`p(x | y = 0, s = 0) < ω p(x | s = 1)`.

Derived here, not the source's: Proposition 1 of M. Hosseini, A. Palmer, W. Manka,
P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical
modelling of nanopore sequencing translocation times reveals latent non-B DNA structures",
Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, defines
`K⋆` by Eq. (3), with the joint densities and the threshold `c`; this rewrites it with the
conditional densities and the weight `ω`.
