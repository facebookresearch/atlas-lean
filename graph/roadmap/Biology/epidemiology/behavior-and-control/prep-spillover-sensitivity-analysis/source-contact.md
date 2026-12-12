# The source's four-group network

Groups `0, 1, 2, 3` are MSM, high-risk heterosexual
females, low-risk heterosexual females and heterosexual males. With contact rates `a i`, mixing
proportions `ηM` (MSM with MSM), `ηH` (MSM with high-risk females), `αH` and `αL` (high- and
low-risk females with MSM) and `ξ` (males with high-risk females), and per-contact transmission
probabilities `βMM` (male to male), `βFM` (female to male) and `βMF` (male to female), the
transmission matrix has rows `(a 0 ηM βMM, a 0 ηH βFM, a 0 (1 - ηM - ηH) βFM, 0)`,
`(a 1 αH βMF, 0, 0, a 1 (1 - αH) βMF)`, `(a 2 αL βMF, 0, 0, a 2 (1 - αL) βMF)` and
`(0, a 3 ξ βFM, a 3 (1 - ξ) βFM, 0)`: the network of the source's system (2).
