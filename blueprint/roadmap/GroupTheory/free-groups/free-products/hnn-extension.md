# HNN extension of a group

Let $G$ be a group, let $A,B\le G$ be subgroups and let $\varphi:A\to B$ be an isomorphism. The **HNN extension** $G\ast_\varphi$ is the quotient of the free product $G\ast\mathbb{Z}$, where $\mathbb{Z}$ is written multiplicatively with generator $t$ (the **stable letter**), by the smallest congruence that identifies $t\,a$ with $\varphi(a)\,t$ for all $a\in A$.

**Properties (not part of the linked definition).** Thus $t\,a\,t^{-1}=\varphi(a)$ in $G\ast_\varphi$ for every $a\in A$. It is universal: for every group $K$, homomorphism $f:G\to K$ and element $x\in K$ with $x\,f(a)=f(\varphi(a))\,x$ for all $a\in A$, there is exactly one homomorphism $G\ast_\varphi\to K$ restricting to $f$ on $G$ and sending $t$ to $x$.

**Convention.** Löh writes the relation as $t^{-1}at=\varphi(a)$; replacing $t$ by $t^{-1}$ identifies the two conventions.

## Sources

- At the Mathlib revision below, the conjugation identity and universal property are given by `HNNExtension.equiv_eq_conj`, `HNNExtension.lift`, `HNNExtension.lift_of`, `HNNExtension.lift_t` and `HNNExtension.hom_ext` in `Mathlib.GroupTheory.HNNExtension`.
- Mathlib, [`HNNExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/HNNExtension.lean#L51 "HNNExtension").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 1.3.10.
