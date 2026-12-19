# Trace as a sum of Frobenius powers

Let $L$ be a finite field with a specified subfield $K$. Write $q=|K|$, $n=[L:K]$, and $i:K\to L$ for the structure map. For every $x\in L$, $i(\operatorname{Tr}_{L/K}(x))=\sum_{j=0}^{n-1}x^{q^j}$. The trace is taken over $K$ and the sum is taken in $L$.

## Idea

Start with x and repeatedly apply Frobenius. The formula computes the trace from that orbit without choosing a matrix for multiplication by x.

## Statements

- [Summing the Frobenius iterates of a field element](summing-the-frobenius-iterates-of-a-field-elemen.md) — `FiniteField.algebraMap_trace_eq_sum_pow`.
