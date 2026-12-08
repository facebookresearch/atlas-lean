# LDSCInput

Multivariable LD-score output for the regular inverse-weighted fitting instance.
The diagonal of `S` contains SNP heritabilities, already on liability scales for case-control
traits; its off-diagonal entries are coheritabilities. `VS` is the sampling covariance of
`vech S`: its diagonal contains squared standard errors, and its off-diagonal dependencies
include overlap between the contributing GWAS. Positive definiteness is a regularity condition
for inverse-covariance weighting, not a property of every sampling covariance matrix.
