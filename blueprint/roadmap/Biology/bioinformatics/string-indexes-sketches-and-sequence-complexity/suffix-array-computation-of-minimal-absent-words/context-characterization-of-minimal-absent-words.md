# Context characterization of minimal absent words

This page asks how a minimal absent word of a word $y$ can be recognized from the letters that immediately precede, in $y$, the occurrences of its longest proper suffix and of that suffix's longest proper prefix.

**Definitions.** Let $y = y[0]\dots y[n-1]$ be a word over an ordered alphabet $\Sigma$ of constant size $\sigma$. Write $y[i..j] = y[i]\dots y[j]$ for the factor of $y$ from position $i$ to position $j$. A word $x$ occurs at position $j$ in $y$ if $x = y[j..j+|x|-1]$. A word $x = x[0]\dots x[m-1]$ of length $m \ge 2$ is a *minimal absent word* of $y$ if $x$ does not occur in $y$ but every proper factor of $x$ does. For a factor $x_1$ of $y$ define the left-context sets

$$B_1(x_1) = \{\, y[j-1] : x_1 \text{ occurs at position } j \,\}, \qquad B_2(x_1) = \{\, y[j-1] : x_1[0..|x_1|-2] \text{ occurs at position } j \,\},$$

that is, the sets of letters that immediately precede an occurrence of $x_1$ and of its longest proper prefix $x_1[0..|x_1|-2]$.

**Lemma.** $x$ is a minimal absent word of $y$ if and only if $x[0] \in B_2(x_1) \setminus B_1(x_1)$, where $x_1 = x[1..m-1]$.

## Expansion

If $p \in B_2(x_1) \setminus B_1(x_1)$, then $p\,x_1[0..|x_1|-2]$ and $x_1$ both occur while $p\,x_1$ does not, so every proper factor of $p\,x_1$ occurs; the converse reads the same facts backwards.

## Sources

- C. Barton, A. Heliou, L. Mouchard, S. P. Pissis, "Linear-time computation of minimal absent words using suffix array", BMC Bioinformatics 15:388 (2014), Lemma 1, <https://doi.org/10.1186/s12859-014-0388-9>, PMCID PMC4297395.
