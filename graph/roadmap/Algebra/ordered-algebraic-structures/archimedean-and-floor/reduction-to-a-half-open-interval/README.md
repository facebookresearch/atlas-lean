# Reduction to a half-open interval

Let $G$ be a linearly ordered Archimedean additive abelian group, let $p>0$ in $G$, and let $a,b\in G$. There is a unique integer $n$ that brings $b$ into $[a,a+p)$ by subtracting $n$ copies of the step $p$. Mathlib chooses this integer as $\operatorname{toIcoDiv}(p,a,b)$; for this choice, $a\le b-n\mathbin{\cdot}p<a+p$, where the dot denotes integer scalar multiplication.

## Idea

A half-open interval chooses a consistent representative at the endpoints instead of keeping two representatives one period apart.

## Statements

- [Reduction to a half-open interval](statement.md) — `sub_toIcoDiv_zsmul_mem_Ico`.
