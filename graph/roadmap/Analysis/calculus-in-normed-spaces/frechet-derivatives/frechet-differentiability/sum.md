# Fréchet derivative of a sum

Let $K$ be a nontrivially normed field and let $E,F$ be normed $K$-vector spaces. At a point $x\in E$, suppose $f,g:E\to F$ have Fréchet derivatives $A,B:E\to F$, respectively. The pointwise sum $f+g$ then has Fréchet derivative $A+B$ at $x$, where $(A+B)(v)=A(v)+B(v)$.

## Sources

- [Mathlib, `HasFDerivAt.add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Add.lean#L201-L203), for the stated formulation.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Proposition 8.3.6, p. 37, for the addition clause for Euclidean maps.
