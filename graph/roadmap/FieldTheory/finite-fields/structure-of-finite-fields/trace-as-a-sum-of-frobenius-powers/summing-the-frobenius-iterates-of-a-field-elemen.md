# Summing the Frobenius iterates of a field element

Let $L$ be a finite field with a specified subfield $K$. Write $q=|K|$, $n=[L:K]$, and $i:K\to L$ for the structure map. For every $x\in L$, $i(\operatorname{Tr}_{L/K}(x))=\sum_{j=0}^{n-1}x^{q^j}$. The trace is taken over $K$ and the sum is taken in $L$.

Source: Mathlib, [FiniteField.algebraMap_trace_eq_sum_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Trace.lean#L49 "FiniteField.algebraMap_trace_eq_sum_pow").
