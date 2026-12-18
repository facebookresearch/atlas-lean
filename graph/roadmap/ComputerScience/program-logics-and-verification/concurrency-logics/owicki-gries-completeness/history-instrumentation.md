# History instrumentation of parallel components

Let $S=[S_1\parallel\cdots\parallel S_n]$ be a fixed parallel program with $n\ge 1$ sequential components in the [Owicki–Gries system](owicki-gries-system-with-auxiliary-variables.md). An assignment is atomic. An $\mathbf{await}$ body contains neither a loop nor another $\mathbf{await}$. Use a state space $\Sigma$ of tuples of natural numbers, one entry per program variable in a fixed order. An array, when present, occupies one entry coding its finite sequence of values.

Write $\lceil a_1,\ldots,a_k\rceil$ for a computable sequence code with computable extraction, $e$ for the code of the empty sequence and $h\frown a$ for appending $a$ to the sequence coded by $h$ and coding the result. Let $\bar x$ be the code of the tuple of all original program values. Use a fresh [auxiliary variable](auxiliary-variables-of-a-parallel-program.md) $z$ for the history. An extended state $(h,s)\in\mathbb N\times\Sigma$ has $z=h$ and original state $s$.

For $1\le i\le n$, write $H_i$ for the assignment $z:=z\frown\lceil i,\bar x\rceil$. Form $S_i^\ast$ by the following replacements in $S_i$:

- Replace an assignment $y:=t$ outside an $\mathbf{await}$ by $\langle H_i;\ y:=t\rangle$, where angle brackets denote an atomic region with guard $\mathrm{true}$.
- For an $\mathbf{await}$ with guard $B$ and body $R$ other than $\mathbf{skip}$, keep $B$ and use $H_i;R$ as the new atomic body. Do not instrument assignments within $R$ separately.

Leave the other constructs unchanged, including tests and waits with body $\mathbf{skip}$. Thus each record uses the state **before** the recorded action. The instrumented program is

$$S^\ast=(z:=e);\ [S_1^\ast\parallel\cdots\parallel S_n^\ast].$$

## Depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §§2.1–2.2, 3 and 3.1 (author copy, pp. 3–5), for coding, initialization and the two replacements.
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), Acta Informatica 15 (1981), 219–232, §4, p. 224, for the list of variables of the whole parallel program.
