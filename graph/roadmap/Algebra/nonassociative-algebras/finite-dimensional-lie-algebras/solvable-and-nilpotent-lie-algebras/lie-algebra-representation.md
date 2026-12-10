# Representation of a Lie algebra

Let $R$ be a commutative ring, $L$ a [Lie algebra](lie-algebra.md) over $R$, and $M$ an $R$-module. Suppose a Lie ring action $[x,m]$ of $L$ on $M$ is given: it is additive in both arguments and satisfies $[x,[y,m]]=[[x,y],m]+[y,[x,m]]$. This action makes $M$ a *Lie module* over the $R$-Lie algebra $L$ (a representation of $L$) when $[t x,m]=t[x,m]$ and $[x,t m]=t[x,m]$ for all $t\in R$, $x\in L$ and $m\in M$.

No finiteness is assumed.

## Remarks

The source defines a representation of a Lie algebra $\mathfrak g$ over a field $k$ on a $k$-vector space $V$ as a homomorphism of Lie algebras $\rho \colon \mathfrak g \to \mathfrak{gl}_V$, a $k$-linear map with $\rho([x, y]) = \rho(x) \rho(y) - \rho(y) \rho(x)$, where $\mathfrak{gl}_V$ is the Lie algebra of $k$-linear endomorphisms of $V$ under the commutator bracket. Milne writes $xv=\rho(x)(v)$; equation (14) on p. 19 expresses the commutator identity above. Additivity and scalar compatibility come from linearity of $\rho$ and of its values.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §1, "Representations", pp. 18–19, with equation (14), and the Lie algebra $\mathfrak{gl}_V$ of Example 1.5, p. 13.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L93 "LieModule"), in `Mathlib.Algebra.Lie.Basic`, over an action satisfying the first two conditions, [`LieRingModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L83 "LieRingModule").
