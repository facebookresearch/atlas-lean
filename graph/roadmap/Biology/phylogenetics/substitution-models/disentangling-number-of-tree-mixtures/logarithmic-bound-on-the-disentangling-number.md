# Logarithmic bound on the disentangling number of lists of phylogenetic trees

For a finite label set $X$ let $\mathcal T_X$ be the set of unrooted trivalent (binary) leaf-labeled trees on $X$, and for $K \subseteq X$ let $T|_K$ be the induced subtree on $K$ (suppressing degree-two vertices). Let $\mathcal T_{X,r}$ be the set of unordered lists (multisets) $S = (T_1, \dots, T_r)$ of $r$ trees in $\mathcal T_X$, with $S|_K = (T_1|_K, \dots, T_r|_K)$. A set $K$ **disentangles** $S_1 \ne S_2$ if $S_1|_K \ne S_2|_K$; let $d(S_1,S_2)$ be the smallest size of such a $K$. The **disentangling number** is

$$D(r) = \max_{n \in \mathbb N}\ \max_{S_1 \ne S_2 \in \mathcal T_{[n],r}} d(S_1, S_2).$$

The rooted disentangling number $RD(r)$ is defined in the same way for unordered lists of rooted binary trees.

**Theorem.** For every integer $r \ge 1$:

1. $RD(r) = 3\big(\lfloor \log_2 r \rfloor + 1\big)$.
2. $D(r) \le RD(r) + 1$, hence

$$3\big(\lfloor \log_2 r \rfloor + 1\big) \le D(r) \le 3\big(\lfloor \log_2 r \rfloor + 1\big) + 1,$$

where the lower bound is due to Humphries. This determines $D(r)$ up to one; the known exact values are $D(1) = 4$ (quartets determine the tree) and $D(2) = 6$.

**Use in mixture identifiability.** If it can be shown, for some value $s \ge D(r)$, that the tree parameters of $r$-class mixtures on $s$-leaf phylogenetic trees are (generically) identifiable under some phylogenetic model, then the tree parameters are (generically) identifiable for $r$-class mixtures on all trees with $t \ge s$ leaves.

## Expansion

Rooting at a fixed leaf reduces unrooted lists to rooted ones at the cost of one label, giving $D(r) \le RD(r) + 1$. A rooted binary tree is determined by its rooted triples, so a list $S$ is encoded by the nonnegative integer array $u_S = \sum_i e_{T_i}$ in the tensor space indexed by the triple-topologies of all $3$-subsets of $X$, with $\|u_S\|_1 = r$. Let $g = 3(\lfloor \log_2 r\rfloor + 1)$. If two lists agree on every label set of size at most $g$, they have equal marginals on the simplicial complex whose faces are the collections of triples covering at most $g$ labels, so $u_{S_1} - u_{S_2}$ is a nonzero integer vector in the kernel of that marginal map. A theorem of Kahle says such a kernel vector has $1$-norm at least $2^{s}$, where $s$ is the size of the smallest non-face; here $s = \lfloor \log_2 r\rfloor + 2$ (that many disjoint triples), which forces $2r \ge \|u_{S_1} - u_{S_2}\|_1 \ge 2^{\lfloor \log_2 r \rfloor + 2} > 2r$, a contradiction.

Derived here, not stated in the source: the linear upper bound $D(r) \le 3r$ fails at $r = 1$, since $D(1) = 4 > 3$. For $r \ge 2$ it follows from the theorem and $D(2) = 6$: $D(2) = 6 = 3 \cdot 2$, and for $r \ge 3$, $3(\lfloor \log_2 r \rfloor + 1) + 1 \le 3r$, as $3 \cdot 2 + 1 = 7 \le 9$ at $r = 3$ and, as $r$ increases, the left side increases by $3$ only at powers of $2$, the right side by $3$ at every step. With the theorem, $s = 3(\lfloor \log_2 r \rfloor + 1) + 1$ leaves suffice in the identifiability statement, so logarithmically many leaves suffice as the base case.

## Remarks

Sullivant attributes to Humphries the bounds $3(\lfloor\log_{2}r\rfloor+1)\leq D(r)\leq 3r$: Humphries [2] established the existence of the disentangling number and bounded it by $3(\lfloor\log_{2}r\rfloor+1)\leq D(r)\leq 3r$, reference [2] being Humphries's PhD thesis (University of Canterbury, 2008). The upper bound fails at $r = 1$, see the Expansion. He gives the exact values: $D(1)=4$ and $D(2)=6$ [4] are the only values of the disentangling number known exactly, reference [4] being Matsen, Mossel and Steel; and he adds that the first, $D(1)=4$, is usually expressed by saying that a tree is determined by its quartets.

## Sources

- Seth Sullivant, "The disentangling number for phylogenetic mixtures", SIAM Journal on Discrete Mathematics 26 (2012), no. 2, 856–859, <https://doi.org/10.1137/110843459>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1107.2880v1.
- Seth Sullivant, "The disentangling number for phylogenetic mixtures", arXiv:1107.2880v1 (2011): the introduction (Humphries's bounds and the exact values), Theorem 2, Proposition 3, Theorem 4, Theorem 5 (Kahle's bound), <https://arxiv.org/abs/1107.2880v1>.
