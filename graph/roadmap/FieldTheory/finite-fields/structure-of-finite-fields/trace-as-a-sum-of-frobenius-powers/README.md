# Trace as a sum of Frobenius powers

Let $L$ be a finite field over a subfield $K$. Write $q=|K|$ for its base-field size, $n=[L:K]$ for the dimension over $K$, and $i:K\to L$ for the inclusion. For $x\in L$, $\operatorname{Tr}_{L/K}(x)$ is the trace of multiplication by $x$ on that $K$-vector space. For every $x\in L$, $i(\operatorname{Tr}_{L/K}(x))=\sum_{j=0}^{n-1}x^{q^j}$. The trace is taken over $K$ and the sum is taken in $L$.

## Idea

Start with $x$ and apply the $q$-power Frobenius $z\mapsto z^q$ repeatedly. Sum the first $n$ terms, counting repetitions even if $x$ returns early; no multiplication matrix has to be chosen.

## Statements

- [Summing the Frobenius iterates of a field element](summing-the-frobenius-iterates-of-a-field-elemen.md) — `FiniteField.algebraMap_trace_eq_sum_pow`.
