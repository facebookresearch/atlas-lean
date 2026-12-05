# Expected number of restriction sites in a random sequence

In a random DNA sequence with independent bases, a fixed recognition word of length $k$ is expected at $(n-k+1)$ times the product of its base probabilities; with four equally likely bases that is $(n-k+1)/4^{k}$, about one site in every $4^{k}$ bases, so $4$-base sites are expected more often than $6$-base sites and those more often than $8$-base sites.

**Setting.** A strand of $n$ bases is modelled by independent random bases $X_1,\dots,X_n$, each equal to $b\in\{\mathrm A,\mathrm C,\mathrm G,\mathrm T\}$ with probability $p_b$, where $p_b\ge0$ and $p_{\mathrm A}+p_{\mathrm C}+p_{\mathrm G}+p_{\mathrm T}=1$, the same at every position. A *recognition word* is a fixed word $w=w_1\cdots w_k$ of $k$ bases with $1\le k\le n$; the enzyme is taken to cut only where this word occurs. The word *occurs at* the start position $i$, for $1\le i\le n-k+1$, if $X_iX_{i+1}\cdots X_{i+k-1}=w$. Let $N$ be the number of start positions at which $w$ occurs, and let $q(w)=p_{w_1}p_{w_2}\cdots p_{w_k}$.

**Statement.**

1. For every start position $i$ the word occurs at $i$ with probability $q(w)$, and the expected number of occurrences is $\mathbb E[N]=(n-k+1)\,q(w)$.
2. If the four bases are equally likely, $p_b=1/4$, then $q(w)=4^{-k}$ and $\mathbb E[N]=(n-k+1)/4^{k}$. The expected number per start position is $4^{-k}$, which is $1/256$, $1/4096$ and $1/65536$ for $k=4,6,8$.
3. Under equal base probabilities, $(n-k+1)/4^{k}$ is strictly decreasing in $k$ for $1\le k<n$: lengthening the recognition word by one base lowers the expected number of sites.
4. If the strand has GC fraction $g\in[0,1]$, with $p_{\mathrm G}=p_{\mathrm C}=g/2$ and $p_{\mathrm A}=p_{\mathrm T}=(1-g)/2$, then a word with $s$ bases G or C has $q(w)=(g/2)^{s}\,((1-g)/2)^{k-s}$. If $g=1/2$ this is $4^{-k}$ for every word; if $g\ne1/2$ it differs from $4^{-k}$ for the word of $k$ G or C bases and for the word of $k$ A or T bases.
5. If $w$ is its own reverse complement, which forces $k$ to be even, a site read on the bottom strand is the same site as one read on the top strand, so $N$ counts the sites of the double-stranded DNA once each. Of the $4^{k}$ words of even length $k$, exactly $4^{k/2}$ are their own reverse complement.

## Context

Molecular biology laboratory methods. The source says that with a 25 percent probability for a given base at each site the frequency of a restriction site is $0.25^{n}$ for an $n$-base site, and gives one site in every 256 bases for the four-base site of AluI, one in every 4,096 for the six-base site of EcoRI and one in every 65,536 for the eight-base site of NotI. The page reads "one site in every $4^{k}$ bases" as the reciprocal of the expected number per start position, as in item 2. The source's five-base and seven-base examples have positions that allow more than one base, so they are not a fixed word and are outside this page. The page says nothing about the spacing or lengths of the fragments, about enzymes with ambiguous or interrupted sites, about sensitivity to methylation, or about real genomes, whose bases are neither independent nor equally frequent. Items 1–5 are computed here from the model; they are not quoted from the source.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Source status.* The source prints the frequency $0.25^{n}$ and the table of site lengths, and says that the recognition sequences it lists are palindromic. Items 1, 3, 4 and 5 are computed here.

*Derivation.* Item 1: the bases are independent, so $\Pr(X_i\cdots X_{i+k-1}=w)=\prod_{j=1}^{k}\Pr(X_{i+j-1}=w_j)=q(w)$. The count $N$ is the sum of the indicators of the $n-k+1$ events, each of probability $q(w)$, so its expectation is $(n-k+1)q(w)$ by linearity; no independence between different start positions is used. Item 2 puts $p_b=1/4$. Item 3: the ratio of the values at $k+1$ and $k$ is $\dfrac{(n-k)/4^{k+1}}{(n-k+1)/4^{k}}=\dfrac{n-k}{4(n-k+1)}<1$. Item 4: a G or C has probability $g/2$ and an A or T has probability $(1-g)/2$; for the word of $k$ G or C bases $q=(g/2)^{k}$, which is $4^{-k}$ only when $g/2=1/4$, and likewise $((1-g)/2)^{k}=4^{-k}$ only when $g=1/2$. Item 5: if $w$ equals its reverse complement then $w_j$ is the complement of $w_{k+1-j}$ for every $j$; for odd $k$ the middle base would be its own complement, which no base is, so $k$ is even, and the first $k/2$ bases may be chosen freely, $4^{k/2}$ ways, after which the others are determined.

## Sources

- *6.4: Restriction Mapping*, Biology LibreTexts, Biochemistry supplemental modules, Lab Notes Part 2, <https://bio.libretexts.org/Bookshelves/Biochemistry/Supplemental_Modules_%28Biochemistry%29/6._Lab_Notes_Part_2/6.4:_Restriction_Mapping>, the sections on the restriction-modification system (palindromic recognition sequences) and on the frequency of restriction sites ($0.25^{n}$, with the table of AluI, EcoRI and NotI), page last modified 6 March 2021.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 34, "Biotechnology and Human Disease", Section II.A, "Specificity".
