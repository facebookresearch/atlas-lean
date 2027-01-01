# A zero trace form forces the derived algebra to act nilpotently

Let $R$ be an integral domain of characteristic zero and $L$ a [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $R$. Let $\rho$ be a [representation](../solvable-and-nilpotent-lie-algebras/lie-algebra-representation.md) of $L$ on an $R$-module $M$ that is free and Noetherian, so every $R$-submodule of $M$ is finitely generated. Suppose the [trace form](trace-form.md) vanishes:

$$
\operatorname{tr}_R\bigl(\rho(x)\circ\rho(y)\bigr)=0
\qquad\text{for all }x,y\in L.
$$

Write $D=[L,L]$ for the $R$-span of all brackets in $L$. Then $M$ is nilpotent as a $D$-module. That is, the sequence

$$
M_0=M,\qquad M_{i+1}=\operatorname{span}_R\{\rho(z)m : z\in D,\ m\in M_i\}
$$

satisfies $M_n=0$ for some integer $n\ge 0$. No finiteness assumption on $L$ is needed.

## Remarks

The source's claims beyond the statement above.

On any nilpotent Lie module, some integer $r\ge 0$ satisfies $T^r=0$ for every action operator $T$ (Mathlib, [`LieModule.exists_forall_pow_toEnd_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L318)).

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/CartanCriterion.lean#L175) and [`LieModule.traceForm_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L58).
- At the same revision, [`LieAlgebra.coe_derivedSeries_one_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L75) for $D$, and [`LieModule.isNilpotent_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L269), [`LieModule.lowerCentralSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L80-L90) and [`LieSubmodule.lieIdeal_oper_eq_linear_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/IdealOperations.lean#L84) for nilpotence of the action.
