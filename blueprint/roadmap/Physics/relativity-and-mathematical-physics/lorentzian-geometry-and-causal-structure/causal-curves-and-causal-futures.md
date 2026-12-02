# Causal curves and causal futures

**Definition.** The timelike future $I^{+}(A)$ and the causal future $J^{+}(A)$ of a set $A$ in a spacetime are the points that $A$ reaches by future-directed timelike curves and by future-directed causal curves, together with $A$ itself for $J^{+}(A)$.

Let $(M, g, T)$ be a [spacetime](spacetime.md).

1. A piecewise smooth curve $\gamma \colon I \to M$ is future-directed timelike (causal) if each one-sided tangent vector $\gamma'(t^{\pm})$ is timelike (causal) and future-directed. Past-directed curves are defined in the same way.
2. For $p, q \in M$, $p \ll q$ if a future-directed timelike curve runs from $p$ to $q$, and $p < q$ if a future-directed causal curve runs from $p$ to $q$; $p \le q$ means $p = q$ or $p < q$.
3. For $A \subseteq M$, $I^{+}(A) = \{q : p \ll q \text{ for some } p \in A\}$ and $J^{+}(A) = \{q : p \le q \text{ for some } p \in A\}$, so $A \subseteq J^{+}(A)$. The pasts $I^{-}(A)$ and $J^{-}(A)$ are defined with past-directed curves.
4. A future-directed causal curve $\gamma \colon [a, b) \to M$ is future inextendible if $\gamma(t)$ has no limit as $t \to b$; past inextendible curves are defined in the same way, and a causal curve on an open interval is inextendible if it is both.

## Depends on

- [Spacetime](spacetime.md)

## Proof depends on

None.

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Subsection 1.2 (piecewise smooth causal curves, whose segments join in the same half cone), Section 2, Definitions 2.1 and 2.2 and the definitions of $I^{\pm}(S)$ and $J^{\pm}(S)$ for sets, and Section 3 (future and past inextendible causal curves). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.2 ($J^{+}(W)$ contains $W$, a causal path of one point being allowed). https://doi.org/10.1103/RevModPhys.92.045004
