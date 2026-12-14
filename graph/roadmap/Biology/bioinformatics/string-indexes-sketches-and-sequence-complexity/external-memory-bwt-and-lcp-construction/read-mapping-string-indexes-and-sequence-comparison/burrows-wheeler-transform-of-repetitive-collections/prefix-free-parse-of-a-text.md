# Prefix-free parse of a text

Fix a window length $w \in \mathbb{N}$, a set $E$ of trigger strings over an alphabet $\Sigma$ with decidable membership in $E$, and two symbols $\#$ and $\dashv$ that are not letters; let $E' = E \cup \{\#, \dashv^{w}\}$. For a text $T$ over $\Sigma$, the **dictionary** $D$ is the set of strings $d$ such that

1. $d$ is a substring of $\# T \dashv^{w}$;
2. exactly one proper prefix of $d$ is in $E'$;
3. exactly one proper suffix of $d$ is in $E'$;
4. every occurrence of an element of $E'$ in $d$ is a proper prefix or a proper suffix of $d$.

Fix a linear order on the letters together with $\#$ and $\dashv$, and compare strings lexicographically. The **parse** $P$ of $T$ lists, for the positions $i = 0, 1, \dots$ of $\# T \dashv^{w}$ from left to right at which an element of $D$ occurs, the rank in $D$, counted from $0$, of the least element of $D$ occurring at $i$.

## Related topics

- [Lemmas of prefix-free parsing](../../prefix-free-parse-lemmas.md): for $w > 0$, triggers of length $w$, and $\#$ and $\dashv$ smaller than every letter, the set $S$ of suffixes longer than $w$ of elements of $D$ is prefix-free, its order is kept by any continuations, every suffix of $\# T \dashv^{w}$ longer than $w$ has exactly one prefix in $S$, the order of these prefixes orders the suffixes, and the permutations sorting $T[i..n-1]\dashv^{w}$ ($i < n$) and $\# T \dashv^{w}$ are exactly the suffix array of $T\dashv$; moreover at most one element of $D$ occurs at each position, and consecutive occurrences of elements of $D$ overlap in exactly $w$ symbols.

## Remarks

Boucher, Gagie, Kuhnle, Langmead, Manzini and Mun state condition 4 as "no other substring of $d$ is in $E^{\prime}$" (arXiv:1803.11245, Section 3, "Theory of Prefix Free Parsing"; they write $\$$ for $\dashv$), and in the same section they build $D$ from occurrences: "Given $T$ and a way to recognize strings in $E$, we can build $D$ iteratively by scanning $\mathtt{\#}\,T\,\mathtt{\$}^{w}$ to find occurrences of elements of $E^{\prime}$, and adding to $D$ each substring of $\mathtt{\#}\,T\,\mathtt{\$}^{w}$ that starts at the beginning of one such occurrence and ends at the end of the next one." Their proof of Lemma 1 likewise counts occurrences ("would contain at least three substrings in $E^{\prime}$").

## Sources

- C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, "Theory of prefix free parsing", Lemmas 1–5, <https://doi.org/10.1186/s13015-019-0148-5>, PMCID: PMC6534911.
- C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free parsing for building big BWTs", arXiv:1803.11245, <https://arxiv.org/abs/1803.11245>, Section 3, "Theory of Prefix Free Parsing": the four conditions defining $D$, the construction of $D$ and $P$, and the proof of Lemma 1.
