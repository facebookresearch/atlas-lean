# Candidate sparsification of loop-based MFE folding

**Setting.** For an RNA sequence $S = S_1 \cdots S_n$ and a loop-based (nearest-neighbour) energy model, the [Zuker recursions](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md) use $W(i,j)$ (MFE of $S_i \cdots S_j$), $V(i,j)$ (MFE with $i$ paired to $j$), and $WM(i,j)$ (MFE of a multiloop fragment), with multiloop parameters $a$ (closing), $b$ (per inner pair) and $c$ (per unpaired base). Introduce $W^p(i,j)$, the MFE of $S_i \cdots S_j$ among structures that decompose into two independent parts, and $WM^2(i,j)$, the MFE of multiloop fragments with at least two inner base pairs. An interval $[k,j]$ is a *W-candidate* if its optimal structure is closed by the pair $k \cdot j$ and cannot be split, $V(k,j) < W^p(k,j)$, and a *WM-candidate* if $V(k,j)+b<WM^p(k,j)$, where $WM^p(k,j)$ is the MFE of multiloop fragments of $S_k \cdots S_j$ that can be partitioned into two independent parts.

**Sparsified recursions.**

$$\widehat{W}^p(i,j) = \min\Bigl\{W(i, j-1),\; \min_{[k,j]\ \text{W-candidate},\, k > i} W(i, k-1) + V(k,j)\Bigr\},$$

$$\widehat{WM}^2(i,j) = \min\Bigl\{WM^2(i, j-1) + c,\; \min_{[k,j]\ \text{WM-candidate},\, k > i} WM(i, k-1) + V(k,j)\Bigr\}.$$

**Results.** Let $Z$ be the total number of candidates and $T$ the maximum number of accessible trace arrows to non-candidates (both at most $n^2$, typically much smaller).

1. The sparsified recursions for $W^p$ and $WM^2$ give the same values as the unsparsified ones (and replacing $WM^p$ accordingly leaves $W$, $V$, $WM$ unchanged). The two equalities are stated formally on [Sparsification of the exterior recursion](../../zuker-s-minimum-free-energy-algorithm/sparse-wp-eq-ext-wp.md) and [Sparsification of the multiloop recursion](../../zuker-s-minimum-free-energy-algorithm/sparse-wm2-eq-frag-wm2.md).
2. $W(1,n)$ is computed in $O(n^2 + nZ)$ time and $\Theta(n + Z)$ space, versus $O(n^3)$ time and $O(n^2)$ space.
3. The minimization over inner base pairs in the recursion for $V$ (interior loops) cannot be restricted to candidates: in the Turner model the sequence GCCAAAAGGGC is a counterexample.
4. With trace arrows stored only for non-candidate entries still accessible during evaluation, and garbage-collected otherwise, the MFE structure (not just its energy) is obtained in $O(n^2 + nZ)$ time and $\Theta(n + Z + T)$ space.

## Remarks

The source's displayed recurrence for $\widehat{WM}^2$ has the term $WM(i,k-1)+V(k,j)$. Its WM-candidate criterion, $V(k,j)+b<WMp(k,j)$, and its proof of Lemma 1, which concludes $WM(k,j)=V(k,j)+b$, carry the inner-pair penalty as $V(k,j)+b$, as does the formal statement on [Sparsification of the multiloop recursion](../../zuker-s-minimum-free-energy-algorithm/sparse-wm2-eq-frag-wm2.md).

## Depends on

- [Zuker's recursion](../../zuker-s-minimum-free-energy-algorithm/zuker-vw.md)
- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)

## Expansion

State item 1's claim about $WM^p$ on its own, beside the two formal equalities it links. Then state items 2–4 as separate pages: the time and space bounds for computing $W(1,n)$, the interior-loop counterexample GCCAAAAGGGC in the Turner model, and the space bound with trace arrows kept only for accessible non-candidate entries.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", *Algorithms for Molecular Biology* (2016), Results (sparsified recurrences and candidate criteria), Lemmas 1–6 and Definition 1. <https://doi.org/10.1186/s13015-016-0071-y> (PMC4842305)
