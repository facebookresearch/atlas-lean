# Worst-case length ratio of GREEDY

Let $S$ range over finite nonempty sets of nonempty strings over finite alphabets, with no member a contiguous substring of a different member. Write $\mathrm{OPT}(S)$ for the length of a shortest string containing every member of $S$ as a contiguous substring. For each $S$, let $g$ range over all outputs of GREEDY on $S$. Its worst-case length ratio is

$$
\rho=\sup_{S,\,g}\frac{|g|}{\mathrm{OPT}(S)}.
$$

Here $|g|$ counts symbols. At each step GREEDY chooses an ordered pair of distinct current strings $s=pq$ and $t=qr$, with $p,r$ nonempty, maximizing $|q|$ over all such pairs and suffix–prefix matches. It replaces $s,t$ by $pqr$. The overlap $q$ may be empty, so a zero-overlap step concatenates the pair. All ties are allowed; the last remaining string is the output. On a singleton the output is the input word. The empty instance and the singleton consisting of the empty word do not contribute a quotient with zero denominator.

## Preprocessing

Before running GREEDY, [remove each input word that is a substring of a different input word](removing-a-contained-word.md). The reduction preserves the shortest common superstrings; tie choices in the definition are made on the reduced instance.

## Depends on

- [Substring-free inputs](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Directed proper overlap](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/overlap.md)
- [Merge along that overlap](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/merge-str.md)
- [Outputs of a greedy execution](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)

## Proof depends on

None.

## Sources

- M. Englert, N. Matsakis and P. Veselý, [*Approximation Guarantees for Shortest Superstrings: Simpler and Better*](https://doi.org/10.4230/LIPIcs.ISAAC.2023.29), ISAAC 2023, §§1–2: worst-case length guarantee, arbitrary tie choices, positive string lengths and substring-free inputs.
- J. Tarhio and E. Ukkonen, [*A greedy approximation algorithm for constructing shortest common superstrings*](https://doi.org/10.1016/0304-3975(88)90167-3), Theoretical Computer Science 57 (1988), §2, Lemma 1 and the definitions of a reduced set and a maximal directed overlap.
- N. Chukhin et al., [*The Greedy Superstring Conjecture Is False*](https://arxiv.org/abs/2609.01365v2), §§2.1–2.2: proper overlap and the merge rule; §5, opening paragraph, uses the supremum over both instances and outputs for the fixed-length version.
