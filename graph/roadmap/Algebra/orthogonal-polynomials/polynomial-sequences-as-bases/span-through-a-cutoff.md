# Spanning all polynomials up to and including a given degree

Let $R$ be a unital ring, not necessarily commutative. Let $(P_n)_{n\ge0}$ be a sequence in $R[X]$ with $\deg(P_n)=n$, where $X$ is central. Fix $m\in\mathbb N$ and suppose that the leading coefficients of $P_0,\ldots,P_m$ are units in $R$. These $m+1$ members have left span

$$\operatorname{span}_R\{P_0,\ldots,P_m\}=\{f\in R[X]:\deg(f)\le m\}.$$

In particular the endpoint polynomial $P_m$ is included. For $m=0$ the right side is the submodule of all constants, including zero. No unit hypothesis is needed on later members.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence.span_degreeLE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L158 "Polynomial.Sequence.span_degreeLE").
