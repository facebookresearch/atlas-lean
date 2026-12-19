# Immunoglobulin Gene Rearrangement Wanted

In one haploid genome, let the positive integers `vH`, `dH`, `jH` count usable heavy-chain
V, D and J genes, and let `vK`, `jK` and `vL`, `jL` count usable V and J genes at the kappa and
lambda loci. Count each choice of one gene of each required kind once, ignoring junctional
diversity, somatic hypermutation, pseudogenes and differences between haplotypes. All such
choices are allowed. A light-chain choice is tagged by its locus and never mixes the two loci.

The heavy-chain count is `vH * dH * jH`, the light-chain count is `vK * jK + vL * jL`, and the
number of heavy–light pairings is the product of the two counts. Each of these three counts is
strictly increasing when any one of its input counts ranges over positive integers with all
others fixed. Adding one heavy-chain V gene adds `dH * jH` heavy-chain choices.

For `38 ≤ vH ≤ 46`, `dH = 23` and `jH = 6`, the heavy-chain count is between 5,244 and 6,348.
For `31 ≤ vK ≤ 35` and `jK = 5`, the kappa count is between 155 and 175. With both sets of
ranges, the heavy–kappa pairing count is between 812,820 and 1,110,900. All bounds are inclusive.

Human gene counts: M.-P. Lefranc and G. Lefranc, *Immunoglobulins or antibodies: IMGT® bridging
genes, structures and functions*, Biomedicines 8(9) (2020), 319, §2.5 and the potential genomic
IGH and IGK repertoires, <https://doi.org/10.3390/biomedicines8090319>. The product-of-counts
convention is discussed by K. J. L. Jackson, M. J. Kidd, Y. Wang and A. M. Collins, *The shape of
the lymphocyte receptor repertoire: lessons from the B cell receptor*, Frontiers in Immunology 4
(2013), 263, section “Biases in combinatorial diversity and the shaping of the repertoire”,
<https://doi.org/10.3389/fimmu.2013.00263>. The conclusions are derived from this counting model;
the sources do not prove the combined statement.
