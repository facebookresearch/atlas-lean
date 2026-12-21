# Percentile score of a kinase-substrate pair

Fix a kinase, given by a real densitometry matrix $P$ with rows indexed by residues $a \in \mathcal{A}$ and columns by finitely many positions $j \in \mathcal{J}$, a finite set $\mathcal{R} \subseteq \mathcal{A}$ of randomized residues and a background $q : \mathcal{A} \to \mathbb{R}$. The kinase scores a peptide $s = (s_j)_{j \in \mathcal{J}}$ with $s_j \in \mathcal{A}$ by its [multiplicative substrate score](normalized-specificity-matrix-and-multiplicative-substrate-score.md): the product of the entries of the specificity matrix $M_{a,j} = P_{a,j} / \sum_{b \in \mathcal{R}} P_{b,j}$ at the residues of $s$, divided by the probability of $s$ under the background,

$$S_M(s) = \frac{\prod_{j \in \mathcal{J}} M_{s_j, j}}{\prod_{j \in \mathcal{J}} q_{s_j}} ,$$

with the convention $x/0 = 0$ in every division. Fix a reference set of $n$ experimentally identified phosphorylation sites, with peptides $r_1, \dots, r_n$; the set is indexed by site, so two sites with the same peptide count twice. Let $F_M$ be the empirical distribution function of the scores of the reference set,

$$F_M(t) = \frac{1}{n} \sum_{i=1}^{n} \mathbf{1}\{S_M(r_i) \le t\} .$$

The percentile score of a candidate substrate $s^\star$ for this kinase is $100 \cdot F_M\big(S_M(s^\star)\big)$: the rank of $s^\star$ within the kinase's own score distribution over the reference phosphoproteome. If the reference set is empty, $F_M = 0$ (by the convention $x/0 = 0$), so the percentile score is $0$.

## Remarks

The percentile score lies in $[0,100]$. Scoring one site against a panel of kinases $M_1,\dots,M_K$ and ranking the resulting percentile scores gives, for each site, an ordering of kinases that is invariant to any strictly increasing reparametrization of an individual kinase's raw scores.

Raw motif scores are not comparable between kinases: a promiscuous kinase with a flat matrix produces scores on a different scale from a kinase with a sharply defined motif, so the largest raw score across a panel would be dominated by scale rather than by specificity. Applying each kinase's own empirical distribution function is the probability-integral transform restricted to the reference set, which maps every kinase to a common uniform-like scale and gives meaning to a ranking of the top $k$ kinases for a site. The choice of reference set matters: it defines the null against which favourability is judged, so a reference restricted to one tissue or one enrichment protocol shifts all percentiles together.

## Sources

- Johnson JL, Yaron TM, Huntsman EM, et al. An atlas of substrate specificities for the human serine/threonine kinome. *Nature* 613:759-766 (2023), Methods, "Matrix processing", "Substrate scoring" and "Kinase enrichment analysis". DOI <https://doi.org/10.1038/s41586-022-05575-3>. PMCID PMC9876800.
