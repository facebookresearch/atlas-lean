# The one-step root extension is purely inseparable

Let $k$ be any field and $E$ the copy of $k$ made into a $k$-algebra by $\iota(a)=[a^p]$, where $p$ is the exponential characteristic of $k$. The extension $E/k$ with this structure map is purely inseparable.

In the power criterion for pure inseparability, each $y\in E$ must have some $y^{p^n}$ in $\iota(k)$ for a nonnegative integer $n$. Here $n=1$ works for every $y$; it need not be the least such integer. In characteristic zero $p=1$ and the structure map already identifies the base with all of $E$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.15, p. 39, for the meaning of pure inseparability in an algebraic field extension. This remark does not construct the one-step root field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [instIsPurelyInseparableAdjoinPthRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/AdjoinPthRoots.lean#L60 "instIsPurelyInseparableAdjoinPthRoots").
