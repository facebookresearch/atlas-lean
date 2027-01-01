# Flory–Stockmayer percolation threshold for two-component multivalent systems

**Setting.** Two multivalent molecular species interact only heterotypically: each molecule of species $1$ carries $s_1 \ge 2$ stickers and each molecule of species $2$ carries $s_2 \ge 2$ stickers, and a bond forms only between a sticker of species $1$ and a sticker of species $2$. Let $f_1, f_2 \in [0,1]$ be the fractions of stickers of each species that are bound.

**Percolation criterion (Flory–Stockmayer).** In the tree-like (no intramolecular loops) mean-field approximation, a system-spanning network forms when

$$f_1 f_2\,(s_1 - 1)(s_2 - 1) > 1 .$$

## Expansion

On a Bethe-lattice picture, a bound sticker of species $1$ leads to a species-$2$ molecule, which offers $s_2 - 1$ further stickers, each bound with probability $f_2$, each leading to a species-$1$ molecule offering $s_1 - 1$ stickers bound with probability $f_1$. The expected number of new branches per two steps is $f_1 f_2 (s_1 - 1)(s_2 - 1)$; when this exceeds $1$, independent offspring give positive probability of survival to infinite depth.

How $f_1 f_2$ varies with the concentrations is a separate matter: it depends on the binding as well as on stoichiometry, and at balanced sticker concentrations both fractions can still be $0$. For their lattice model, Choi, Dar and Pappu discuss percolation lines on which this product is largest near balance and falls off for a large excess of either species. They also discuss tie lines of nonzero slope in the two-phase regime, whose dilute-phase endpoints can vary from one tie line to another; along a fixed tie line only the phase fractions vary. So the single-component notion of a fixed saturation concentration does not carry over.

## Sources

- J.-M. Choi, F. Dar, R. V. Pappu, "LASSI: A lattice model for simulating phase transitions of multivalent proteins", PLoS Computational Biology 15(10) (2019) e1007028, Results ("Percolation lines have parabolic shapes", "Binodals for systems defined by obligate heterotypic interactions will form closed loop ellipses", "Slopes of tie lines ..."), <https://doi.org/10.1371/journal.pcbi.1007028> (PMC6822780).
- P. J. Flory, "Molecular size distribution in three dimensional polymers. I. Gelation", Journal of the American Chemical Society 63 (1941) 3083–3090.
