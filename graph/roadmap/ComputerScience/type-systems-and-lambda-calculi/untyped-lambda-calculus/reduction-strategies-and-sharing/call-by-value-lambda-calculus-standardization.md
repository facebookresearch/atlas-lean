# Plotkin: the call-by-value lambda calculus and its standardization

Restricting beta to value arguments gives a confluent calculus with a standardization theorem. A closed term evaluates under call-by-value to some value exactly when it is convertible to a value, and the value returned is convertible to, though not always identical with, any given one.

**Theorem (Plotkin, 1975).** Consider untyped lambda terms without constants, identified up to $\alpha$-conversion. Values are variables and abstractions. The rule $\beta_v$ is $(\lambda x.\, M)\, V \to M[V/x]$ for $V$ a value; $\to_v$ is its compatible closure (contraction anywhere, including under $\lambda$), $\twoheadrightarrow_v$ its reflexive–transitive closure and $=_v$ the generated equivalence. Left reduction $\mapsto_v$ is the restriction of $\to_v$ to contraction in evaluation position: $(\lambda x.\, M)\, V \mapsto_v M[V/x]$; if $M \mapsto_v M'$ then $M\, N \mapsto_v M'\, N$; and if $N \mapsto_v N'$ then $V\, N \mapsto_v V\, N'$ for a value $V$. It never reduces under $\lambda$. For a closed term $M$, $\mathrm{eval}_v(M) = N$ means $M \mapsto_v^* N$ with $N$ a value. Then:

(i) (Church–Rosser.) $\to_v$ is confluent; hence $M =_v N$ implies that $M$ and $N$ have a common $\twoheadrightarrow_v$-reduct, and every term has at most one $\beta_v$-normal form.

(ii) (Standardization.) Standard reduction sequences are defined inductively: a variable alone is standard; if $M \mapsto_v M_2$ and $M_2, \dots, M_k$ is standard then $M, M_2, \dots, M_k$ is standard; if $M_1, \dots, M_j$ and $N_1, \dots, N_k$ are standard then $M_1 N_1, \dots, M_j N_1, M_j N_2, \dots, M_j N_k$ is standard; and if $M_1, \dots, M_j$ is standard then $\lambda x.\, M_1, \dots, \lambda x.\, M_j$ is standard. If $M \twoheadrightarrow_v N$ then there is a standard reduction sequence from $M$ to $N$.

(iii) (Evaluation.) For closed $M$: $\mathrm{eval}_v(M)$ is defined if and only if $M =_v V$ for some value $V$; and in that case $\mathrm{eval}_v(M) =_v V$.

The value $\mathrm{eval}_v(M)$ need not be $V$ itself. For $M = \lambda x.\, (\lambda y.\, y)(\lambda z.\, z)$ and $V = \lambda x.\, \lambda z.\, z$ we have $M =_v V$, but $\mathrm{eval}_v(M) = M$, since left reduction does not reduce under $\lambda$, and $M \ne V$.

## Expansion

Confluence is proved with parallel $\beta_v$-reduction, which is closed under substitution of parallel-reduced values and has the diamond property. Standardization rests on a permutation lemma: a step that is not a left-reduction step can be postponed past a later left-reduction step, provided that contracting a redex in a non-evaluation position never creates a left-reduction redex that was not already present as a residual.

For (iii), suppose $M =_v V$. Confluence gives a common reduct $N$ of $M$ and $V$; since $V$ is a value and reductions of values are values, $N$ is a value. Standardization turns $M \twoheadrightarrow_v N$ into a standard sequence, and the left-reduction steps at its start reach a value $N'$ with $N' \twoheadrightarrow_v N$. That value is $\mathrm{eval}_v(M)$, and $N' =_v V$. The converse is immediate, because left reduction is contained in $\to_v$.

Key unstated prerequisites needed before this node is ready for formalization:

- Values, the compatible closure $\to_v$, and left reduction $\mapsto_v$ as a deterministic relation on closed terms.
- Parallel $\beta_v$-reduction, its substitution lemma and diamond property.
- Standard reduction sequences and the permutation lemma.
- The lemma that every reduct of a value is a value.

## Depends on

- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)
- [Parallel β-reduction](../beta-reduction-and-confluence/parallel-beta-reduction.md)

## Proof depends on

- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)
- [Parallel β-reduction](../beta-reduction-and-confluence/parallel-beta-reduction.md)
- [Parallel reduction is substitutive](../beta-reduction-and-confluence/parallel-reduction-is-substitutive.md)
- [Diamond property of parallel reduction](../beta-reduction-and-confluence/diamond-property-of-parallel-reduction.md)
- [The standardization theorem](../beta-reduction-and-confluence/standardization-theorem.md)

## Sources

- G. D. Plotkin, "Call-by-name, call-by-value and the λ-calculus", *Theoretical Computer Science* 1(2) (1975), 125–159, [https://doi.org/10.1016/0304-3975(75)90017-1](https://doi.org/10.1016/0304-3975(75)90017-1) (the call-by-value part: the Church–Rosser and standardization theorems for $\lambda_V$ and their corollary relating $\mathrm{eval}_V$ to conversion; the pure calculus here is the special case with no constants).
