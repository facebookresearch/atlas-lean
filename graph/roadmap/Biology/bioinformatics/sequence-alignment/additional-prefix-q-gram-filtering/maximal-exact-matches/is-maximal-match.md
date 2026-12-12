# Maximal exact matches and maximal unique matches

Let $R$ (the reference, of length $n$) and $Q$ (the query, of length $m$) be lists over a type with decidable equality, let $L$ be a natural number (the minimum length) and let $U$ be a list of lists (the texts in which the match must be unique). Positions are zero-based, and $R[i, i + \lambda)$ denotes the window $R[i], R[i + 1], \dots, R[i + \lambda - 1]$.

- A triple $(i, j, \lambda)$ of natural numbers is an *exact match* of $R$ and $Q$ when $\lambda \ge 1$, $i + \lambda \le n$, $j + \lambda \le m$ and the windows $R[i, i + \lambda)$ and $Q[j, j + \lambda)$ are equal.
- An exact match is *maximal* when it extends neither to the left ($i = 0$, or $j = 0$, or $R[i - 1] \ne Q[j - 1]$) nor to the right ($i + \lambda = n$, or $j + \lambda = m$, or $R[i + \lambda] \ne Q[j + \lambda]$).
- The predicate `IsMaximalMatch` holds of $U$, $R$, $Q$, $L$ and $(i, j, \lambda)$ when $(i, j, \lambda)$ is a maximal exact match with $\lambda \ge L$ whose string $R[i, i + \lambda)$ occurs exactly once in each list $T$ of $U$: exactly one offset $k$ has $k + \lambda \le |T|$ and $T[k, k + \lambda) = R[i, i + \lambda)$, overlapping occurrences counted.

The minimum lengths $L = 0$ and $L = 1$ impose nothing beyond $\lambda \ge 1$, and an empty $U$ imposes no uniqueness. With $U$ empty these are the *maximal exact matches* (MEMs) of length at least $L$; with $U = [R]$ the *maximal unique matches* (MUMs), unique in the reference; and with $U = [R, Q]$ the matches unique in both the reference and the query. The triple $(i, j, \lambda)$ is the match $(i + 1, j + 1, \lambda)$ of one-based positions.

These names follow the MUMmer4 paper's description of the `mummer` program of the MUMmer3 pipeline (Marçais et al. 2018, quoted under Remarks), which gives maximality and the minimum length only in words; the conditions above are the precise form this definition gives them. In that usage a maximal unique match need be unique only in the reference. Abouelhoda, Kurtz and Ohlebusch (2004) define a maximal unique match differently (Definition 3.4, quoted under Remarks): it asks for uniqueness in both sequences, it applies to a string rather than to a triple of positions, in place of maximality to the left and to the right it asks that the string be contained in no longer string occurring exactly once in each sequence, and it sets no minimum length.

## Remarks

The source's claims beyond the statement above. Marçais et al., section "Design and implementation", subsection "MUMmer3 implementation", p. 3: "The mummer program finds exact matches between pair of sequences that are maximal in length and at l bases long. By default, mummer finds all matches between a query sequence and a reference sequence that are unique in the reference, called Maximal Unique Matches (MUMs). A command-line option allows mummer to instead find all matches that are unique in both the query and the reference, or to find all Maximal Exact Matches (MEMs) regardless of uniqueness. The “MEM” option should be used with care, as it can produce very large amounts of output when the input sequences contain numerous repeats." Abouelhoda, Kurtz and Ohlebusch, Section 3.4, p. 60: "Definition 3.4. Given two sequences $S_1$ and $S_2$, a MUM is a sequence that occurs exactly once in $S_1$ and once in $S_2$, and is not contained in any longer such sequence."

## Sources

- G. Marçais, A. L. Delcher, A. M. Phillippy, R. Coston, S. L. Salzberg and A. Zimin, *MUMmer4: A fast and versatile genome alignment system*, PLoS Comput. Biol. 14(1) (2018), e1005944, <https://doi.org/10.1371/journal.pcbi.1005944>: section "Design and implementation", subsection "MUMmer3 implementation", p. 3.
- M. I. Abouelhoda, S. Kurtz and E. Ohlebusch, *Replacing suffix trees with enhanced suffix arrays*, J. Discrete Algorithms 2 (2004), 53–86, <https://doi.org/10.1016/S1570-8667(03)00065-0>: Section 3.4, Definition 3.4, p. 60.
