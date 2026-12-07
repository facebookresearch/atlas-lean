# Rollback is optimal for general retroactivity

Any data structure can be made partially retroactive by rolling back and replaying the $r$ later operations, and for general data structures nothing asymptotically better is possible: some structure with constant-time operations needs $\Omega(r)$ time per retroactive operation.

**Rollback (upper bound).** Given a RAM data structure whose operations each take $T(n)$ worst-case time, there is a partially retroactive data structure supporting the same operations in $O(T(n))$ time and their retroactive versions in $O(r\,T(n))$ time. It logs every memory change so that it can be undone; a retroactive change at time $t$ undoes the last $r$ operations, applies the change, and performs those $r$ operations again, which may now act differently.

**Lower bound.** There is a data structure in the straight-line-program model supporting its updates and queries in $O(1)$ time per operation such that any partially retroactive data structure for the same operations needs $\Omega(r)$ time for updates or for queries, both worst case and amortized, in the history-dependent algebraic-computation-tree model, the integer-RAM model and the generalized real-RAM model.

The witness keeps two values $X$ and $Y$, initially $0$, with updates $\mathrm{addX}(c)$: $X \gets X + c$, $\mathrm{addY}(c)$: $Y \gets Y + c$ and $\mathrm{mulXY}()$: $Y \gets X \cdot Y$, and a query returning $Y$. After the $m = 2n+1$ updates

$$\mathrm{addY}(a_n),\ \mathrm{mulXY}(),\ \mathrm{addY}(a_{n-1}),\ \mathrm{mulXY}(),\ \dots,\ \mathrm{mulXY}(),\ \mathrm{addY}(a_0),$$

$X = 0$ and $Y = a_0$: since $X$ stays $0$, each $\mathrm{mulXY}()$ resets $Y$ to $0$. Retroactively inserting $\mathrm{addX}(x)$ before the first update ($r = m$) makes the present value of $Y$ equal to $a_0 + a_1 x + \dots + a_n x^n$, by Horner's rule, and evaluating a degree-$n$ polynomial with arbitrary coefficients at a given $x$ needs $\Omega(n)$ arithmetic operations over any infinite field, whatever preprocessing of the $a_i$ was done. Repeating the change and query pair gives the amortized bound.

In the stronger cell-probe model with cells of at least $\log_2 n$ bits the bound weakens to $\Omega\bigl(\sqrt{r / \log r}\bigr)$ amortized time for updates or for queries, for a structure with $O(1)$-time operations on the word RAM and $O(\log n)$-time operations on a pointer machine. Restricted classes escape the bound: data structures with commutative and invertible operations are partially retroactive at no extra cost.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Proof depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)

## Expansion

- Rollback correctness and cost: logging each memory write lets the last r operations be undone in time proportional to their running time.
- Polynomial-evaluation lower bound: evaluating a degree-n polynomial with preprocessed arbitrary coefficients needs Omega(n) arithmetic operations in the history-dependent algebraic-computation-tree model (Motzkin's theorem in the straight-line-program case), also in the integer-RAM and generalized real-RAM models.
- Cell-probe variant: reduction from dynamic convolution, whose cell-probe lower bound is Omega(sqrt(n)); with r = Theta(n log n) this is Omega(sqrt(r / log r)).

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 3.1, Theorem 1 (rollback method), Theorem 2 and its proof (the $X$, $Y$ polynomial-evaluation witness and the models of computation; the proof's sentence giving $Y = 0$ after the update sequence overlooks the final $\mathrm{addY}(a_0)$) and Theorem 3 with its proof (cell-probe bound $\Omega(\sqrt{r/\log r})$ via dynamic convolution, $r = \Theta(n \log n)$)
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
