# Logarithmic bound on the disentangling number of lists of phylogenetic trees

Two different multisets of $r$ phylogenetic trees on the same labels can always be told apart by restricting them to some set of about $3\log_2 r$ labels, and this many labels are needed.

**Definitions.** For $n \in \mathbb N$ and a set $K$ of labels in $\{1, \dots, n\}$:
- An unrooted binary (trivalent) phylogenetic tree $T$ on $\{1, \dots, n\}$ is compared up to label-preserving isomorphism through its displayed quartets. Its [restriction](unrooted-restriction.md) $T|_K$ is the set of quartets $ab|cd$ that $T$ displays on distinct labels $a, b, c, d \in K$.
- A rooted binary phylogenetic tree on $\{1, \dots, n\}$ is a binary hierarchy of clusters. Its restriction to $K$ intersects every cluster with $K$ and removes the empty set, which suppresses degree-two vertices.
- For a multiset $S = (T_1, \dots, T_r)$ of trees, $S|_K = (T_1|_K, \dots, T_r|_K)$, again as a multiset.

The [disentangling number](disentangling-number.md) $D(r) \in \mathbb N \cup \{\infty\}$ is the least $k$ with the following property. For every $n$, and every two multisets $S_1 \ne S_2$ of $r$ unrooted binary trees on $\{1, \dots, n\}$, some set $K$ of at most $k$ labels has $S_1|_K \ne S_2|_K$. The [rooted disentangling number](rooted-disentangling-number.md) $RD(r)$ is defined in the same way for multisets of rooted binary trees.

**Theorem** (Sullivant's Theorems 2 and 4 and Proposition 3, with Humphries's lower bound). For every integer $r \ge 1$:

1. $RD(r) = 3\big(\lfloor \log_2 r \rfloor + 1\big)$.
2. $D(r) \le RD(r) + 1$, hence

$$3\big(\lfloor \log_2 r \rfloor + 1\big) \le D(r) \le 3\big(\lfloor \log_2 r \rfloor + 1\big) + 1.$$

## Remarks

The source's claims beyond the statement above.

- The bounds the source attributes to Humphries: "Humphries [2] proved that the disentangling number exists, and gave the bounds $3(\lfloor\log_{2}r\rfloor+1)\leq D(r)\leq 3r$" (Introduction), reference [2] being Humphries's PhD thesis (University of Canterbury, 2008).
- The exact values: "the only exactly known values of the disentangling number are $D(1)=4$ and $D(2)=6$ [4]", reference [4] being Matsen, Mossel and Steel, and "This first value $D(1)=4$, is usually stated as saying that "the quartets determine the tree"" (Introduction).
- Use in mixture identifiability: "Indeed, if it can be shown, for some value $s \ge D(r)$, that the tree parameters of r class mixtures on s-leaf phylogenetic trees are (generically) identifiable under some phylogenetic model, then the tree parameters are (generically) identifiable for r class mixtures all trees with $t \ge s$ leaves." (Introduction).

## Sources

- Seth Sullivant, "The disentangling number for phylogenetic mixtures", SIAM Journal on Discrete Mathematics 26 (2012), no. 2, 856–859, <https://doi.org/10.1137/110843459>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1107.2880v1.
- Seth Sullivant, "The disentangling number for phylogenetic mixtures", arXiv:1107.2880v1 (2011): the introduction (Humphries's bounds and the exact values), Theorem 2, Proposition 3, Theorem 4, Theorem 5 (Kahle's bound), <https://arxiv.org/abs/1107.2880v1>.
