# The PSL(2, p) case of Pyber's conjecture (Kourovka 20.74(b)), as a statement

There is a natural number $N$ such that for
every prime $p$ the following holds. Let $G = \mathrm{PSL}(2, p)$ be the quotient of
$\mathrm{SL}(2, \mathbb{Z}/p\mathbb{Z})$ by its center. If $G$ has a subset $S$ with
$g s g^{-1} \in S$ and $s^{-1} \in S$ for all $g \in G$ and $s \in S$, with more than
$|G| / \log_2 |G|$ elements, and with $S^2 = \{st : s, t \in S\}$ different from $G$, then
$p \le N$. In other words, only finitely many groups $\mathrm{PSL}(2, p)$ with $p$ prime have such
a subset.

The Kourovka Notebook answers Problem 20.74(b): "The conjecture is proved for the groups $PSL(2,p)$
(S. V. Skresanov, Bull. London Math. Soc., 57, no. 11 (2025), 3429–3440)." (arXiv:1401.0300v48).
Skresanov's Corollary 3 reads: "Let $G$ be a finite simple group of Lie type of bounded rank, and
let $A \subseteq G$ be a normal subset satisfying $|A| > |G|/\log_2|G|$ and $A^{-1} = A$. If $|G|$
is large enough in terms of the rank, then $A^2 = G$." The paper adds: "Note that part (b) of
Pyber's question about $G = \mathrm{PSL}_2(p)$ follows from the above corollary." (read in
arXiv:2406.12506v1).

As of 7 December 2026, the Lean statement `finitelyManyPSL2WithLargeNormalSubset_holds` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Its refereed source, in the form quoted above, is S. V.
Skresanov, Bull. London Math. Soc. 57(11) (2025), 3429–3440, Corollary 3 (numbering of
arXiv:2406.12506v1), https://doi.org/10.1112/blms.70161. The problem is solved in the form of this
Lean statement only.

## Sources

- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, arXiv:1401.0300v48, Problem 20.74(b) (L. Pyber), https://arxiv.org/abs/1401.0300v48; S. V. Skresanov, Expanders and growth of normal subsets in finite simple groups of Lie type, Bull. London Math. Soc. 57(11) (2025), 3429–3440, https://doi.org/10.1112/blms.70161, Corollary 3 (numbering of arXiv:2406.12506v1).
