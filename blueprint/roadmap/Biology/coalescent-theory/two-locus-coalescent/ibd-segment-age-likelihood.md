# Ibd Segment Age Likelihood

The **likelihood of the age** `g` (in generations) of an IBD segment of genetic length `l` (in
Morgans), `L(g) = 2 g exp (-2 l g)`. In the source's model, which is assumed here and not derived,
the length of a randomly chosen IBD segment whose most recent common ancestor lived `g > 0`
generations ago is exponential with rate `2 g`; for `l ≥ 0`, `L(g)` is the density of that law at
`l` (`ibdSegmentAgeLikelihood_eq_exponentialPDFReal`).
