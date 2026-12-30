# Differences of support functions are dense

Let $Z$ be a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}$$

(a compact subset of $\mathbb R^Z$), and $u(p) = u \cdot p$ for $p \in \Delta(Z)$. For a nonempty closed $A \subseteq \Delta(Z)$, its *support function* is $\sigma_A(u) = \max_{p \in A} u \cdot p$, a continuous function on $\mathcal U$. Mixtures of sets are

$$\lambda A + (1-\lambda) B = \{\lambda a + (1-\lambda) b : a \in A, b \in B\}.$$

$p^*$ is the uniform lottery.

Let

$$H^* = \{s(\sigma_A - \sigma_B) : s \ge 0,\ A, B \subseteq \Delta(Z) \text{ nonempty closed convex}\}.$$

**Lemma.** $H^*$ is a linear subspace of $C(\mathcal U)$, closed under pointwise maximum and minimum, containing the constants, and dense in $C(\mathcal U)$ for the sup norm.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `ContinuousMap.sublattice_closure_eq_top`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L163-L166.
  For the lattice Stone–Weierstrass step.
- ATLAS-Lean, `MathlibExt.Economics.MenuSupportFunctionsWanted.menuSupportFunctions_mixture_union_singleton_ball`
  (`library/Domains/Economics/MenuSupportFunctions.lean`, lines 176–201), for the support functions
  of mixtures, unions, singleton menus, and balls.
- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A (p. 290) defines $H^*$ and states that it is a dense linear subspace and a vector lattice. It cites the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemma 10, and Dekel, Lipman and Rustichini (2001), Lemma 11. (not read; unverified)
