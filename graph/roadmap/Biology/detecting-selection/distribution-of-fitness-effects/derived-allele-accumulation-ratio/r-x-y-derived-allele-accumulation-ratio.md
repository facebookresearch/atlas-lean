# The $R_{X/Y}$ statistic

Let populations $X$ and $Y$ descend from a common ancestral population and let ancestral states be fixed by an outgroup. At each variable site $i$ of a class of sites (e.g. synonymous or non-synonymous), $d_{Xi}$ of $n_{Xi}$ sampled chromosomes from $X$ carry the derived allele, and similarly $d_{Yi}$ of $n_{Yi}$ from $Y$. Define

$$L_{X\neg Y} = \sum_i \frac{d_{Xi}}{n_{Xi}}\Big(1 - \frac{d_{Yi}}{n_{Yi}}\Big), \qquad L_{Y\neg X} = \sum_i \frac{d_{Yi}}{n_{Yi}}\Big(1 - \frac{d_{Xi}}{n_{Xi}}\Big), \qquad R_{X/Y} = \frac{L_{X\neg Y}}{L_{Y\neg X}}.$$

At every site with a nonempty sample from each population, draw one chromosome uniformly and independently from each sample. If this is possible at every site, $L_{X\neg Y}$ is the expected number of sites where the draw from $X$ carries the derived allele and the draw from $Y$ does not; $L_{Y\neg X}$ interchanges $X$ and $Y$. Divisions follow the convention $x/0 = 0$: a site with no sampled chromosome from a population counts as having derived-allele proportion $0$ in that population, and $R_{X/Y} = 0$ when $L_{Y\neg X} = 0$. This convention belongs to the formal definition: the source's definition gives no rule for an empty sample (Online Methods, *Statistics*).

## Remarks

The source's claims beyond the statement above. Do, Balick, Li, Adzhubei, Sunyaev and Reich use $R_{X/Y}$ to compare how effectively selection removed deleterious mutations in the two populations. They give $1$ as the expected value of $R_{X/Y}$ when the two lineages have kept the same mutation rate since they separated and selection has removed deleterious mutations as effectively in one population as in the other, and they read the ratio as moving in one direction only as the difference between the mutation loads of the two populations changes (Results, *No significant differences in the load of deleterious mutations across human populations*, first paragraph). Their standard errors come from a weighted block jackknife that leaves out, in turn, each of 100 contiguous segments of the data (Online Methods, *Weighted Block Jackknife to estimate standard errors*).

See [Expected counts in the $R_{X/Y}$ statistic and their neutral expectation](../accumulation-ratio-spec.md).

## Sources

- R. Do, D. Balick, H. Li, I. Adzhubei, S. Sunyaev and D. Reich, "No evidence that selection has been less effective at removing deleterious mutations in Europeans than in Africans", Nature Genetics 47 (2015), 126–131, <https://doi.org/10.1038/ng.3186>, read in the author manuscript PMC4310772, <https://pmc.ncbi.nlm.nih.gov/articles/PMC4310772/>: Online Methods, *Statistics* (the definition of $L_{X\neg Y}$ and $R_{X/Y}$); Results, *No significant differences in the load of deleterious mutations across human populations*, first paragraph; Online Methods, *Weighted Block Jackknife to estimate standard errors*.
