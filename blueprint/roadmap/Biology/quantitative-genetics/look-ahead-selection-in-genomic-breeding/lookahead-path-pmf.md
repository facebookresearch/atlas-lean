# Lookahead Path PMF

The founder-origin sampling process of the look-ahead simulation on `n + 1` loci, with
`k = T - t` generations: the path weight `pathWeight` on founder-origin sequences of the
uniform initial distribution `lookaheadInit` at the first locus and the Markov transition
kernel `lookaheadTrans` at the corrected pair-change probability `lookaheadR` at each
gap. This is the approximating chain of the simulation, explicitly separate from
the exact biological founder-origin process `exactOriginPMF`.
