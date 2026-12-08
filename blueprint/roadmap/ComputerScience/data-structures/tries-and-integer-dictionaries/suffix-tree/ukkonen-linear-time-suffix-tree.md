# Ukkonen’s linear-time online suffix tree construction

Let $T$ have length $n$ over an alphabet whose size is bounded independently of $n$. On a word RAM with constant-time access to text symbols and transition tables, Ukkonen’s Algorithm 2 constructs the unmarked compressed suffix tree in $O(n+1)$ time and space. After phase $i$, it holds exactly $\mathrm{STree}(T_{\le i})$ and has used only the first $i$ symbols. Leaf edges share a right endpoint, so advancing the prefix does not visit all its leaves.

Let $r_i$ be the active point after phase $i$, with $r_0$ the root. Count depth in text symbols, using depth $-1$ for the auxiliary state. The walk from $r_{i-1}$ to $r_i$ follows suffix links, which each subtract one from depth, then follows one transition symbol, which adds one. Counting the starting position but not the final position gives $\operatorname{depth}(r_{i-1})-\operatorname{depth}(r_i)+2$ visits. Their total is at most $2n$. Apart from canonization, each visit needs only constant work: testing an edge, splitting or inserting it if needed, and using a suffix link. The fixed alphabet bounds lookup cost.

There are $O(n)$ calls to `canonize`. Each whole edge it consumes deletes a nonempty prefix of the interval still to be canonized. Across all phases the interval grows only by appending the next input symbol, at most $n$ symbols in total. Thus at most $n$ whole-edge steps occur, and canonization also costs $O(n+1)$ in total. Constant setup covers the empty string. The space bound holds at every prefix.

## Depends on

- [Unmarked compressed suffix tree](unmarked-compressed-suffix-tree.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [One-symbol update of the unmarked suffix tree](suffix-tree-phase-update.md): the update preserves the scanned-prefix tree and locates the next active point.
- [Linear space of the unmarked suffix tree](unmarked-suffix-tree-linear-space.md): the number of states and edges of every prefix is bounded, with their labels stored as positions.

## Sources

- E. Ukkonen, On-line construction of suffix trees, Algorithmica 14 (1995), 249–260, Sections 2–4, Lemma 2, Theorems 1 and 2. <https://doi.org/10.1007/BF01206331>
