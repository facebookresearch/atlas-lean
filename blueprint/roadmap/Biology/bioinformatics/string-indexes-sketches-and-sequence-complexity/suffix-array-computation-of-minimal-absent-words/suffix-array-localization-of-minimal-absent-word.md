# Suffix-array localization of minimal absent words

This page asks where the longest proper suffix of a minimal absent word of a word $y$ can be found as a factor of $y$, in terms of the suffix array and the longest-common-prefix array of $y$.

**Definitions.** Let $y = y[0]\dots y[n-1]$ be a word over an ordered alphabet $\Sigma$ of constant size $\sigma$. Write $y[i..j] = y[i]\dots y[j]$ for the factor of $y$ from position $i$ to position $j$. A word $x = x[0]\dots x[m-1]$ of length $m \ge 2$ is a *minimal absent word* of $y$ if $x$ does not occur in $y$ but every proper factor of $x$ does. Let $\mathrm{SA}$ be the suffix array of $y$: the array of the starting positions of the $n$ suffixes $y[j..n-1]$ listed in increasing lexicographic order, so that the suffix at rank $i$ is $y[\mathrm{SA}[i]..n-1]$. For $1 \le i \le n-1$ let $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes at ranks $i-1$ and $i$, with $\mathrm{LCP}[0] = 0$ and, since no suffix has rank $n$, $\mathrm{LCP}[n] = 0$.

**Lemma.** If $x$ is a minimal absent word of $y$ and $x_1 = x[1..m-1]$, then for some rank $i \in [0, n-1]$ either $x_1 = y[\mathrm{SA}[i] .. \mathrm{SA}[i] + \mathrm{LCP}[i]]$ or $x_1 = y[\mathrm{SA}[i] .. \mathrm{SA}[i] + \mathrm{LCP}[i+1]]$.

## Expansion

Take an occurrence of $x[0..m-2]$ at $j$ and of $x_1$ at $k$: the suffixes starting at $j+1$ and $k$ share exactly $x_2 = x[1..m-2]$ as longest common prefix (it cannot extend, or $x$ would occur), so all $\mathrm{LCP}$ values between their ranks are at least $m-2$ with equality somewhere; the extreme rank achieving equality spells $x_1$ through one of the two candidate windows.

## Sources

- C. Barton, A. Heliou, L. Mouchard, S. P. Pissis, "Linear-time computation of minimal absent words using suffix array", BMC Bioinformatics 15:388 (2014), Lemma 2, <https://doi.org/10.1186/s12859-014-0388-9>, PMCID PMC4297395.
