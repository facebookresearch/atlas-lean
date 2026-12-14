# Rodeh–Pratt–Even linear-time LZ77 parsing via suffix trees

Rodeh, Pratt and Even compute the Lempel–Ziv parsing of a string, in which each phrase is the longest prefix of the remaining text that already occurs earlier, in linear time and space over a fixed alphabet, using a suffix tree of the whole string.

**Theorem (Rodeh, Pratt and Even, 1981).** Fix a finite alphabet $\Sigma$. For $T = T[1..n] \in \Sigma^n$, $n \ge 1$, the greedy Lempel–Ziv factorization $T = f_1 f_2 \cdots f_z$ is defined left to right: if phrase $f$ starts at position $p$, then $f$ is the longest nonempty prefix of $T[p..n]$ that also occurs in $T$ starting at some position $p' < p$ (the occurrence may overlap $f$), or the single letter $T[p]$ if no nonempty prefix has such an occurrence. There is a deterministic algorithm on a random-access machine with words of $\Theta(\log n)$ bits that computes this factorization, together with an earlier starting position $p'$ for every phrase of length at least $2$, in

$$
O(n)
$$

time and space, the constant depending on $|\Sigma|$ only.

## Expansion

Build the suffix tree of $T\#$, for an end marker $\#$ not in $\Sigma$, in $O(n)$ time (fixed alphabet), and annotate every node with the minimum starting position $\mathrm{first}(\nu)$ of a suffix in its subtree, by one bottom-up pass. To compute the phrase starting at $p$, descend from the root along the path spelled by $T[p..n]$ and stop at the deepest point whose node $\nu$ (the node at or below the stopping point on the edge) has $\mathrm{first}(\nu) < p$: the string depth of that point is the phrase length and $\mathrm{first}(\nu)$ is a source. Since $\mathrm{first}$ decreases towards the root, the stopping point is well defined, and an occurrence starting before $p$ may overlap position $p$.

The descent for a phrase of length $\ell$ costs $O(\ell + 1)$ time, because each step either consumes one letter of the phrase or stops, so the total over all phrases is $O(n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Suffix trees and their linear-time construction for a constant-size alphabet.
- Bottom-up computation of the minimum leaf label in every subtree.
- Monotonicity of the minimum starting position along root-to-leaf paths, which makes the greedy descent stop at the longest previously occurring prefix.
- The equivalence between greedy phrases and longest prefixes with an earlier, possibly overlapping, occurrence.

## Depends on

- [Size $z$ of the greedy LZ77 factorization](../string-attractors-and-repetitiveness-measures/lz77-factorization-size.md)

## Proof depends on

- [Size $z$ of the greedy LZ77 factorization](../string-attractors-and-repetitiveness-measures/lz77-factorization-size.md)
- [Suffix tree](../../data-structures/tries-and-integer-dictionaries/suffix-tree/suffix-tree.md)
- [Ukkonen’s linear-time online suffix tree construction](../../data-structures/tries-and-integer-dictionaries/suffix-tree/ukkonen-linear-time-suffix-tree.md)

## Sources

- M. Rodeh, V. R. Pratt and S. Even, "Linear Algorithm for Data Compression via String Matching", Journal of the ACM 28(1) (1981), 16–24, [https://doi.org/10.1145/322234.322237](https://doi.org/10.1145/322234.322237) (main result: linear-time computation of the Lempel–Ziv parsing via a suffix tree, as stated in the abstract).
