# Inserting a site of the window changes nothing

Let $R$ be a binary matrix of $n$ sampled
haplotypes at the sites $1, \dots, S$ of a region, $w$ a window (a set of sites) and $e \in w$.
Then $\mathrm{SAFE}_w(e)$, the SAFE score of $e$ in the haplotypes restricted to the sites of
$w \cup \{e\}$ in increasing order, is the SAFE score of $e$ in the haplotypes restricted to the
sites of $w$, in increasing order (and each is absent exactly when the other is).

## Sources

- derived here, for the SAFE scores of the mutations of a window of A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna, *Identifying the favored mutation in a positive selective sweep*, Nature Methods 15 (2018) 279–282, read in the version on PubMed Central (PMC6231406) (Online Methods, section "iSAFE: integrated Selection of Allele Favored by Evolution").
