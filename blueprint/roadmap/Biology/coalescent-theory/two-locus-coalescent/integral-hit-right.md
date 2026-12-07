# Integral hit right

Exact one-sided detection probability for two sampled haploid copies (Temple–Thompson
§§2.1–2.3 and Eq. (5)). `N` counts gene copies (`2D` for `D` diploid individuals); one coalescent
time unit spans `N` generations. Given pair time `t`, two paths of `Nt` meioses each must survive
`w` Morgans at rate one per Morgan per meiosis. The survival `exp(-2Nwt)` averaged over
`t ~ Exp(1)` gives `1/(1+2Nw)`, or `1/(1+4Dw)` in diploid individual counts.
