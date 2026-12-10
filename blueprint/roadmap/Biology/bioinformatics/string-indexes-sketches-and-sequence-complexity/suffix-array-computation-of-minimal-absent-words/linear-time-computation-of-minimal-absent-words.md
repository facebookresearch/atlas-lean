# Linear-time computation of minimal absent words

This page is about computing all minimal absent words of a word $y$ of length $n$ from its suffix array and longest-common-prefix array, and about the time and space this computation needs.

**Definitions.** Let $y = y[0]\dots y[n-1]$ be a word over an ordered alphabet $\Sigma$ of constant size $\sigma$. Write $y[i..j] = y[i]\dots y[j]$ for the factor of $y$ from position $i$ to position $j$. A word $x$ occurs at position $j$ in $y$ if $x = y[j..j+|x|-1]$. A word $x = x[0]\dots x[m-1]$ of length $m \ge 2$ is a *minimal absent word* of $y$ if $x$ does not occur in $y$ but every proper factor of $x$ does. For a factor $x_1$ of $y$ define the left-context sets

$$B_1(x_1) = \{\, y[j-1] : x_1 \text{ occurs at position } j \,\}, \qquad B_2(x_1) = \{\, y[j-1] : x_1[0..|x_1|-2] \text{ occurs at position } j \,\}.$$

Let $\mathrm{SA}$ be the suffix array of $y$: the array of the starting positions of the $n$ suffixes $y[j..n-1]$ listed in increasing lexicographic order, so that the suffix at rank $i$ is $y[\mathrm{SA}[i]..n-1]$. For $1 \le i \le n-1$ let $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes at ranks $i-1$ and $i$, with $\mathrm{LCP}[0] = 0$ and, since no suffix has rank $n$, $\mathrm{LCP}[n] = 0$. Reporting a letter $a$ of $B_2(S_j) \setminus B_1(S_j)$ means reporting the word $a\,S_j$. A top-down (bottom-up) stack pass visits the ranks $i$ of $\mathrm{SA}$ and $\mathrm{LCP}$ in increasing (decreasing) order, keeping on a stack the $\mathrm{LCP}$ values of the factors that are prefixes of the suffix being visited.

**Theorem.** All minimal absent words of $y$ are obtained by computing $B_1$ and $B_2$ for the $2n$ candidate factors $S_{2i} = y[\mathrm{SA}[i]..\mathrm{SA}[i]+\mathrm{LCP}[i]]$ and $S_{2i+1} = y[\mathrm{SA}[i]..\mathrm{SA}[i]+\mathrm{LCP}[i+1]]$ and reporting each letter of $B_2(S_j) \setminus B_1(S_j)$; with a top-down and a bottom-up stack pass over $\mathrm{SA}$ and $\mathrm{LCP}$ this takes $O(n)$ time and space, each minimal absent word being reported in constant time as a tuple $\langle a, (i,j)\rangle$ meaning $x = a\, y[i..j]$.

For example, $y = \mathtt{AABABABB}$ has exactly seven minimal absent words: $\mathtt{AAA}$, $\mathtt{AABABB}$, $\mathtt{AABB}$, $\mathtt{BAA}$, $\mathtt{BABABA}$, $\mathtt{BBA}$, $\mathtt{BBB}$.

## Expansion

Since there are only $2n$ candidates and each left-context set has at most $\sigma$ letters, the number of minimal absent words is $O(\sigma n)$, matching the known upper bound, and the algorithm is linear for fixed $\sigma$. Minimal absent words are used as alignment-free signatures for comparing genomes.

## Sources

- C. Barton, A. Heliou, L. Mouchard, S. P. Pissis, "Linear-time computation of minimal absent words using suffix array", BMC Bioinformatics 15:388 (2014), Theorem 1, <https://doi.org/10.1186/s12859-014-0388-9>, PMCID PMC4297395.
