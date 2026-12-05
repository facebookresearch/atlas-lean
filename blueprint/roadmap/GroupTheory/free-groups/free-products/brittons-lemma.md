# Britton's lemma

Let $G$ be a group, let $A,B\le G$ be subgroups, let $\varphi:A\to B$ be an isomorphism, and put $A_{+1}=A$ and $A_{-1}=B$. Consider a product

$$
g_0\,t^{u_1}g_1\,t^{u_2}g_2\cdots t^{u_n}g_n\qquad(g_k\in G,\ u_k\in\{+1,-1\})
$$

in the HNN extension $G\ast_\varphi$ that contains no **pinch**: there is no index $1\le k<n$ with $g_k\in A_{u_k}$ and $u_{k+1}=-u_k$. If such a product lies in the image of $G$, then $n=0$, so it contains no occurrence of $t$.

## Sources

- Mathlib, [`HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L683 "HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Outlook 2.3.8, item 2 (HNN extensions; stated with the stable letter inverted, $t^{-1}at=\vartheta(a)$, see the HNN extension page).
