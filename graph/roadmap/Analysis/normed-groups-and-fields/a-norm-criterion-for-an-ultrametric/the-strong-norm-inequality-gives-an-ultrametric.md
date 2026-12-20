# The strong norm inequality gives an ultrametric distance

Let $G$ be a group with seminorm $\|\cdot\|$ and its induced pseudodistance $d$. If $\|xy\|\le\max(\|x\|,\|y\|)$ for all $x,y\in G$, then $d(x,z)\le\max(d(x,y),d(y,z))$ for all $x,y,z\in G$. The strong triangle inequality does not require distinct points to have positive distance.

Source: Mathlib, [`IsUltrametricDist.isUltrametricDist_of_forall_norm_mul_le_max_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Ultra.lean#L50 "IsUltrametricDist.isUltrametricDist_of_forall_norm_mul_le_max_norm").
