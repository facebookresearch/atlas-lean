# Reduction to a half-open interval

Let $G$ be a linearly ordered Archimedean additive abelian group, let $p>0$ in $G$, and let $a,b\in G$. There is a unique integer $n$ that brings $b$ into $[a,a+p)$ by subtracting $n$ copies of the step $p$. Mathlib chooses this integer as $\operatorname{toIcoDiv}(p,a,b)$; for this choice, $a\le b-n\mathbin{\cdot}p<a+p$, where the dot denotes integer scalar multiplication.

Source: Mathlib, [`sub_toIcoDiv_zsmul_mem_Ico`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/ToIntervalMod.lean#L52 "sub_toIcoDiv_zsmul_mem_Ico").
