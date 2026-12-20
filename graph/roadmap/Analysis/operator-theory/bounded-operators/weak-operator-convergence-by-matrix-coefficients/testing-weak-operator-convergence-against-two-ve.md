# Testing weak operator convergence against two vectors

Let $E$ be a module equipped with a topology and additive commutative group structure over a real- or complex-like field, and let $F$ be a Hilbert space over that field. Let $I$ be an index type, $L$ a filter on $I$, and $A:E→F$ a continuous linear map. A family of continuous linear maps $(T_i:E→F)_{i∈I}$ converges to $A$ along $L$ in the weak operator topology exactly when $⟪y,T_i x⟫→⟪y,Ax⟫$ along that filter for every $x∈E$ and $y∈F$.

Source: Mathlib, [`ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/WeakOperatorTopology.lean#L47 "ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto").
