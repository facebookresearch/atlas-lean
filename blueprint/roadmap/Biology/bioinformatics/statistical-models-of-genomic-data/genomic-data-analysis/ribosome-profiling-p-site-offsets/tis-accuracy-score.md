# TIS accuracy score

This page defines the TIS accuracy score. It is a quality measure for P-site assignment in ribosome-profiling data. It compares the profile of assigned P-sites just before and just after annotated translation initiation sites.

Consider ribosome-profiling reads whose P-sites have been assigned, and transcripts with annotated translation initiation sites (TIS, the start codons). Positions $x$ are integers that count nucleotides relative to the first nucleotide of the start codon. Negative positions lie upstream of the start codon, in the $5'$ untranslated region. Positions $x \ge 0$ lie downstream of the start codon, at the beginning of the coding sequence. The profile $f(x)$ is the number of assigned P-sites at position $x$, counted over all the transcripts, which are aligned on their start codons. For integers $a \le b$, $[a, b]$ denotes the integer positions $x$ with $a \le x \le b$. Write $3 \mid x$ for "$x$ is divisible by $3$". The positions with $3 \mid x$ are in frame with the start codon. In-frame periodicity is the three-nucleotide periodicity of the profile, seen as P-sites concentrated at these in-frame positions.

**Definition.** With $f(x)$ the profile of assigned P-sites relative to the TIS, the score, called the TIS accuracy score,
$$\frac{\sum_{x \in [0, 14],\ 3 \mid x} f(x)}{\sum_{x \in [-15, 14],\ 3 \mid x} f(x)}$$
equals $1$ when in-frame periodicity appears only downstream of the start codon and decreases as spurious periodicity appears in the $5'$ untranslated region.

## Expansion

Because translating ribosomes advance codon by codon, correctly placed P-sites show three-nucleotide periodicity inside coding sequences only, which the TIS accuracy score measures in a 30-nucleotide window around the start codon.

## Sources

- F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater, G. Viero, "riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data", PLoS Computational Biology 14 (2018) e1006169, Results (TIS accuracy score definition), <https://doi.org/10.1371/journal.pcbi.1006169> (PMC6112680).
