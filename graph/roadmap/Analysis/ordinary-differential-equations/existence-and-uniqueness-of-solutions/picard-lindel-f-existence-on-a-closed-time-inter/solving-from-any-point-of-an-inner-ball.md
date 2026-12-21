# Solving from any point of an inner ball

Let $E$ be a real Banach space, $I=[t_-,t_+]$, $t_0∈I$, and $x_0∈E$. Let $a,r,L,K≥0$. Assume a field $v:ℝ×E→E$ is $K$-Lipschitz in its space variable on the closed ball $B$ of radius $a$ about $x_0$ for each time in $I$, continuous on $I$ for each fixed point of $B$, and bounded in norm by $L$ on $I×B$. If $L\max(t_+-t_0,t_0-t_-)≤a-r$, then for each $x$ in the closed ball of radius $r$ about $x_0$ there is a curve $γ:ℝ→E$ with $γ(t_0)=x$ and derivative $v(t,γ(t))$ within $I$ at each $t∈I$.

Source: Mathlib, [`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L57 "IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt").
