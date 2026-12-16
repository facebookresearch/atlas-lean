# Charleston-Steel recursion for the leaves needed to fix a maximum parsimony root state

Let $R$ be a set of $r \ge 2$ character states, $a \in R$, and let $T_k$ be the fully bifurcating rooted tree of height $k$ (with $2^k$ leaves). For a character $f$ on the leaves, Fitch's bottom-up pass assigns each leaf $\{f(\ell)\}$ and each internal vertex with children labeled $A, B$ the set $A * B$, where $A * B = A \cap B$ if $A \cap B \neq \emptyset$ and $A * B = A \cup B$ otherwise; the root label $X_\rho$ is exactly the set of maximum parsimony root states. For $A\subseteq R$, let $f_{k,r}^A$ be the minimum number of leaves in state $a$ over characters with $X_\rho=A$, with value $+\infty$ if no such character exists, and $f_{k,r} = f_{k,r}^{\{a\}}$, the minimum number of $a$-leaves for which maximum parsimony unambiguously reconstructs $a$ at the root. By the standard decomposition of $T_{k+1}$ into two copies of $T_k$,

$$ f_{k+1,r}^A = \min\bigl\{ f_{k,r}^B + f_{k,r}^C : B, C \subseteq R,\ |B|, |C| \le 2^k,\ B * C = A \bigr\}. $$

The minimum over no eligible pair is $+\infty$.

Charleston and Steel conjectured that $f_{k,r} = f_{k-p,r} + f_{k-p-1,r}$ when $r = 2p$, and $f_{k,r} = 2 f_{k-p,r}$ when $r = 2p - 1$.

**Main Theorem 2 for two and four states.** If $r = 2$, then $f_{k+1,2} = f_{k,2} + f_{k-1,2}$ for every $k \ge 1$. If $r = 4$, then $f_{k+1,4} = f_{k-1,4} + f_{k-2,4}$ for every $k \ge 4$.

For $r = 2p$ with $p \ge 1$, the initial values satisfy $f_{0,r} = 1$, $f_{k,r} = 2$ for $1 \le k \le p$, $f_{p+1,r} = 3$, and $f_{k,r} \le 4$ for $p+1 < k \le r$. So the conjecture holds for $r = 2$ and $r = 4$ (nucleotides) and all $k \ge r+1$. For $r = 6$ and $r = 8$ it fails at small $k$ (the source's values $f_{5,6} = f_{6,8} = 3$ differ from the conjectured ones), and for some even $r$ it also fails at some $k \ge r+1$, as the Remarks record.

**Odd number of states.** The conjecture fails in general for odd $r$: for $r = 2p - 1$, $p \ge 2$, it predicts $f_{p+1,r} = 2 f_{1,r} = 4$, but in fact $f_{p+1,r} = 3$ (Observation 1). For $r = 3$ (Main Theorem 1), $f_{2,3} = 2$, $f_{3,3} = 3$, and for all $k \ge 3$, $f_{k+1,3} = 2 f_{k,3}^{A_2} = 2 f_{k-1,3}$, where $A_2$ is any two-element set containing $a$. The recursion therefore holds for $r = 3$ once the initial conditions are adjusted.

General monotonicity facts used along the way, each under the hypothesis $|A| \le 2^k$ for every $f_{k,r}^A$ involved, with $A_i$ denoting a set with $a \in A_i \subseteq R$ and $|A_i| = i$: for $k \ge 1$, $f_{k,r}^A \le f_{k,r}^B$ whenever $|A| \ge |B|$ and $a \in A \cap B$ (Theorem 1); $f_{k,r}^A \le f_{k+1,r}^A$ (Theorem 2); $f_{k+1,r}^{A_i} = f_{k,r}^{A_{i-1}} = f_{k-(i-2),r}$ for $i = 2, \dots, r$ and $k + 1 \ge i - 1$ (Theorem 3); and $f_{k+1,r}^{A_i} \le f_{k+1,\tilde r}^{A_i}$ for $2 \le \tilde r \le r$ and $i \in \{1, \dots, \tilde r\}$ (Theorem 4).

## Remarks

The source's claims beyond the statement above. Herbst and Fischer state Main Theorem 2 for every even number $r = 2p$ of states: $f_{k+1,r} = f_{k-p+1,r} + f_{k-p,r}$ for all $k \ge r$ wherever the quantities are defined, and the note after it concludes that the conjectured identity holds for every even $r$ and every $k \ge r$ (arXiv:1702.01436v1, Section 2.4, Main Theorem 2 and the note after it). Both claims fail for $r = 10$ and $r = 20$: `Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves.minLeaves_singleton_values` gives $f_{12,10} = 5$ while $f_{7,10} + f_{6,10} = 6$ (the case $k = 11 \ge r$), and $f_{22,20} = 5$ while $f_{12,20} + f_{11,20} = 6$ (the case $k = 21 \ge r$).

## Depends on

- [Fitch's algorithm](../../../../likelihood-and-parsimony/small-parsimony-problem/fitch.md)
- [Fitch's root set is the set of optimal root states](../../../../likelihood-and-parsimony/small-parsimony-problem/fitch-set-eq.md)

## Expansion

Fitch's operation gives the recursion for $f_{k+1,r}^A$ directly: the root set is $B * C$ for the root sets $B, C$ of the two subtrees, and the subtrees can be filled independently. The difficulty is the minimum over all pairs $(B, C)$. Lemmas on how $f^A$ depends only on $|A|$, and its monotonicity in $|A|$, $k$ and $r$, reduce the minimum to a short list of candidates (Corollary 1): to get $\{a\}$ at the root one either intersects $\{a\}$ with a large set, or intersects two sets containing $a$ whose other states are disjoint. Identifying $f_{k+1,r}^{A_i}$ with $f_{k-i+2,r}$ (Theorem 3) turns each candidate into a sum of two values of $f_{\cdot,r}$, and the source compares them with the monotonicity in $k$ to reach its Main Theorem 2. Lemma 2 gives the initial values and bounds for even $r$ recorded above. For odd $r$ the extra candidate $2 f_{k,r}^{A_1 \cup D_{p-1}}$ appears, and a direct construction on $T_{p+1}$ with three $a$-leaves refutes the predicted value $4$.

## Sources

- Lina Herbst, Mareike Fischer, "Ancestral Sequence Reconstruction with Maximum Parsimony", Bulletin of Mathematical Biology 79 (2017), 2865–2886, <https://doi.org/10.1007/s11538-017-0354-6>. Published version of arXiv:1702.01436, cited next; locators there refer to the arXiv version.
- Lina Herbst, Mareike Fischer, "Ancestral sequence reconstruction with Maximum Parsimony", arXiv:1702.01436v1 (2017). Conjecture 1, Observation 1, Lemma 1, Theorems 1-4, Corollary 1, Main Theorems 1 and 2, Lemma 2. <https://doi.org/10.48550/arXiv.1702.01436>
- Lean: `Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves.minLeaves` defines $f_{k,r}^A$ as above, `Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves.minLeaves_succ` proves the recurrence, and `Domains.Biology.Phylogenetics.ParsimonyRootStateLeaves.minLeaves_singleton_two_four` proves Main Theorem 2 for two and four states as stated above.
