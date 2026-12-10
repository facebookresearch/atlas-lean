# Representation of a Lie algebra

Let $R$ be a commutative ring, $L$ a [Lie algebra](lie-algebra.md) over $R$ and $M$ an $R$-module, with a map $L \times M \to M$, $(x, m) \mapsto [x, m]$. Then $M$ is a *Lie module* over $L$, also called a *representation* of $L$ on $M$, when for all $x, y \in L$, $m, n \in M$ and $t \in R$:

- the action is additive in each argument: $[x + y, m] = [x, m] + [y, m]$ and $[x, m + n] = [x, m] + [x, n]$;
- the bracket of $L$ acts as the commutator: $[x, [y, m]] = [[x, y], m] + [y, [x, m]]$;
- the action is compatible with scalars in each argument: $[t x, m] = t [x, m]$ and $[x, t m] = t [x, m]$.

No finiteness is assumed. The Lie algebra $L$ acting on itself by its bracket is a Lie module, the *adjoint representation*.

The source defines a representation of a Lie algebra $\mathfrak g$ over a field $k$ on a $k$-vector space $V$ as a homomorphism of Lie algebras $\rho \colon \mathfrak g \to \mathfrak{gl}_V$, a $k$-linear map with $\rho([x, y]) = \rho(x) \rho(y) - \rho(y) \rho(x)$, where $\mathfrak{gl}_V$ is the Lie algebra of $k$-linear endomorphisms of $V$ under the commutator bracket. Writing $x v$ for $\rho(x)(v)$, the source calls $V$ a $\mathfrak g$-module, and the conditions above, with $[x, v] = x v$, are those of its equation (14).

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §1, "Representations", pp. 18–19, with equation (14), and the Lie algebra $\mathfrak{gl}_V$ of Example 1.5, p. 13.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L93 "LieModule"), in `Mathlib.Algebra.Lie.Basic`, over an action satisfying the first two conditions, [`LieRingModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L83 "LieRingModule").
