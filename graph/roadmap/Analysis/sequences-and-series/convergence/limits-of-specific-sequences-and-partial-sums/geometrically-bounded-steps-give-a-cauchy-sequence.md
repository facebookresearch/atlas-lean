# Geometrically bounded steps give a Cauchy sequence

Let $(X,d)$ be a pseudometric space and let $(u_n)_{n\ge 0}$ be a sequence in $X$. Let $r,C\in\mathbb R$ with $r<1$. Suppose that

$$
d(u_n,u_{n+1})\le C r^n\qquad(n\ge 0).
$$

Then $(u_n)$ is Cauchy: for each $\varepsilon>0$ there is a natural number $N$ such that $d(u_m,u_n)<\varepsilon$ whenever $m,n\ge N$.

No completeness assumption is made. There is no separate sign condition on $C$ or $r$, and $r^0=1$ even for $r=0$.

## Sources

- Mathlib, [`cauchySeq_of_le_geometric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L527-L528), [hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L510-L514).
