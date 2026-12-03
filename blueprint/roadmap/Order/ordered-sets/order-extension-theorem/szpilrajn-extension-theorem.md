# Szpilrajn extension theorem

Let $\alpha$ be a type and $r$ a binary relation on $\alpha$ that is a partial order: reflexive, transitive and antisymmetric. Then there is a binary relation $s$ on $\alpha$ that is a linear order (a partial order that is total: for all $x, y$, $s(x, y)$ or $s(y, x)$) and extends $r$: $r(x, y)$ implies $s(x, y)$ for all $x, y \in \alpha$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `extend_partialOrder` (Bhavik Mehta), https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Extension/Linear.lean#L27-L29, with the classes `IsPartialOrder` and `IsLinearOrder` at https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Unbundled.lean#L35-L43.
- E. Szpilrajn, "Sur l'extension de l'ordre partiel", *Fundamenta Mathematicae* 16 (1930), 386–389, <https://doi.org/10.4064/fm-16-1-386-389>.
