# Two-step P-site offset estimation

In ribosome-profiling reads, the P-site sits at a distance from the read ends that can vary with read length. This page sets out how riboWaltz computes this distance, the P-site offset, for each read length. It uses the reads that overlap annotated start codons.

Consider ribosome-profiling reads that overlap annotated translation initiation sites (TIS), grouped by read length $L \in [L_{\min}, L_{\max}]$, and a flanking length $\mathrm{FL} \ge 0$ (reads with an end within $\mathrm{FL}$ nucleotides of the start codon are discarded). For each length bin let $f_L^{5'}(x)$ and $f_L^{3'}(x)$ be the numbers of read $5'$ and $3'$ ends at position $x$ relative to the first nucleotide of the start codon. These are the occupancy profiles of the $5'$ and $3'$ extremities. Let $N$ be the number of TIS-overlapping reads. For a multiset $S$, $\operatorname{Mode}(S)$ is its most frequent value, and the frequency of that mode is the number of elements of $S$ equal to it. A local maximum of an occupancy profile is a position where the profile has a peak, that is, where it is not exceeded by its values at the neighbouring positions.

**Definition.** The temporary offsets $5'\mathrm{tPO}_L$ and $3'\mathrm{tPO}_L$ of length $L$ are the positions of the global maxima
$$f_L^{5'}(-5'\mathrm{tPO}_L) \ge f_L^{5'}(x)\ \ \forall x \in [-L + \mathrm{FL},\, -\mathrm{FL}], \qquad f_L^{3'}(3'\mathrm{tPO}_L) \ge f_L^{3'}(x)\ \ \forall x \in [\mathrm{FL} - 1,\, L - \mathrm{FL} - 1].$$
Assigning to each of the $N$ TIS-overlapping reads the temporary offsets of its length gives the read-level multisets $5'\mathrm{tPO}_R$ and $3'\mathrm{tPO}_R$. The optimal offset $\mathrm{oPO}$ is the more frequent of the two modes, $\operatorname{Mode}(5'\mathrm{tPO}_R)$ and $\operatorname{Mode}(3'\mathrm{tPO}_R)$ (ties go to the $5'$ end), and that choice fixes the optimal extremity. For each length $L$ whose offset at the optimal extremity differs from $\mathrm{oPO}$, let $\mathrm{LMP}_L$ be the set of distances from the TIS of the local maxima of the occupancy profile at the optimal extremity ($f_L^{5'}$ or $f_L^{3'}$). The corrected offset is the local maximum closest to the optimal one,
$$\mathrm{cPO}_L = \operatorname*{arg\,min}_{x \in \mathrm{LMP}_L} |x - \mathrm{oPO}| .$$

## Expansion

The P-site sits at a roughly fixed distance from one end of the protected fragment, but that distance varies with fragment length because of ribosome conformations and nuclease digestion. A per-length global maximum is noisy for rare lengths and can be pulled by ribosomes near but not on the start codon, producing offsets that jump between lengths differing by one nucleotide. The most abundant read population gives a reliable reference, and choosing for every other length the local maximum nearest to that reference keeps offsets coherent across lengths while still using each length's own occupancy profile.

## Sources

- F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater, G. Viero, "riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data", PLoS Computational Biology 14 (2018) e1006169, Design and implementation (Identification of the P-site position), <https://doi.org/10.1371/journal.pcbi.1006169> (PMC6112680).
