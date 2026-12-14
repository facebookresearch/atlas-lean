# Linear lower bound for general retroactivity

There is a data structure supporting updates and queries in $O(1)$ time in the straight-line-program model, for which partially retroactive implementations in the history-dependent algebraic-computation-tree model, integer RAM, and generalized real RAM cannot make both updates and queries sublinear in the affected suffix length $r$. There are worst-case and amortized lower bounds of $\Omega(r)$ in the stated models. Thus the dependence on $r$ in the general rollback method cannot be improved in those models without restricting the data structure or changing the model.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)

## Proof depends on

- [Rollback and replay for RAM histories](rollback-and-replay-for-ram-histories.md)
- [Retroactive Horner evaluation](retroactive-horner-evaluation.md)
- The polynomial-evaluation lower bounds in the stated computation models, allowing preprocessing of arbitrary coefficients before the evaluation point is supplied.

## Proof sketch

The two-register witness has constant-time ordinary operations. Prepare the history of $2n+1$ updates representing the coefficients and insert the evaluation point $x$ before them, so $r=2n+1$. Querying the present evaluates the polynomial. The lower bound used by Demaine, Iacono and Langerman is $\Omega(n)$ for the insertion and query together, regardless of preprocessing the coefficients. Including deletion of the inserted update lets an adversary repeat evaluation rounds on the same coefficient history; the history-dependent lower bound allows earlier operations in the preprocessing for the next hard evaluation. Each round has a constant number of data-structure operations, and $n=\Theta(r)$, giving the amortized bound as well. The straight-line case uses Motzkin's polynomial-evaluation lower bound.

This lower bound concerns arbitrary data structures, not special operation families. For example, [commutative and invertible operations](commutative-invertible-operations-give-partial-retroactivity-for-free.md) admit a different partial-retroactivity transformation. The [cell-probe bound](cell-probe-lower-bound-for-retroactivity.md) is weaker and uses another witness.

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 3.1, Theorem 1 (rollback method), Theorem 2 and its proof (the $X$, $Y$ polynomial-evaluation witness and the models of computation; the proof's sentence giving $Y = 0$ after the update sequence overlooks the final $\mathrm{addY}(a_0)$) and Theorem 3 with its proof (cell-probe bound $\Omega(\sqrt{r/\log r})$ via dynamic convolution, $r = \Theta(n \log n)$)
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
- G. S. Frandsen, J. P. Hansen and P. B. Miltersen, “Lower bounds for dynamic algebraic problems”, *Information and Computation* 171(2) (2001), 333–349, as used in the proof of Theorem 2.
