# Cascaded Hω proofs

For closed terms, a weak βΩ head normal form is either $\Omega$ (the unsolvable case) or a solvable
term without a head β-redex whose abstraction and argument are both closed. Write $\to_w$ for weak
βΩ-reduction and $\to_w^*$ for zero or more steps.

A **cascaded proof** is defined by the form of its conclusion:

- A degenerate endpiece joins its two sides by weak reductions to a common weak βΩ head normal form.
- For a final ω-rule, each premise proof must be cascaded.
- In a nondegenerate normal endpiece, each intervening weak conversion is displayed as two weak reductions
  to a common term. All these common terms must be in weak βΩ head normal form. For each applicative
  link $A_i P_i=_\omega A_i Q_i$, the arm from $A_i P_i$ into the preceding common term must be the single
  contraction $(\lambda x.X)P_i\to_w X[P_i/x]$, with $X$ not of the form $\lambda y_1\ldots y_r.x X_1\cdots X_m$
  (head variable the displayed $x$). The proof of each direct ω-rule conclusion $P_i=_\omega Q_i$ must
  itself be cascaded.

## Depends on

- [Normal endpieces of Hω proofs](normal-endpieces.md)
- [Weak βΩ-reduction](weak-beta-omega-reduction.md)
- [Head normal forms and solvable terms](../head-normal-forms-and-solvable-terms.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §7, opening definition of weak βΩ head normal form and Definitions 7.2–7.3, pp. 9–10.
