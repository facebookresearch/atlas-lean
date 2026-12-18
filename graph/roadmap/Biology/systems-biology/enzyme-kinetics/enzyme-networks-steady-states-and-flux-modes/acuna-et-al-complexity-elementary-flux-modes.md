# Acuna et al. theorem: counting elementary flux modes is #P-complete and finding constrained modes is NP-hard

For metabolic networks given by a stoichiometric matrix with all reactions irreversible, finding a shortest elementary flux mode is NP-hard and counting elementary flux modes is #P-complete.

Let $N\in\mathbb Z^{m\times r}$ be a stoichiometric matrix with all reactions irreversible, as in the nonnegative-flux representation of the source (a reversible reaction being split into two irreversible columns, whose two-cycles are excluded as trivial there), with flux cone $\mathcal C=\{v\in\mathbb R^r:\ Nv=0,\ v\ge0\}$. An elementary flux mode is a nonzero $v\in\mathcal C$ whose support is minimal among supports of nonzero vectors of $\mathcal C$, identified up to positive scaling; equivalently it spans an extreme ray of the pointed cone $\mathcal C$.

**Theorem (Acuna, Chierichetti, Lacroix, Marchetti-Spaccamela, Sagot and Stougie, 2009).** Under the hypotheses above, for this input class the problem of finding an elementary flux mode of minimum support size is NP-hard, and the problem of counting the elementary flux modes is #P-complete:

$$
\mathrm{SHORTEST\text{-}EFM}\ \text{is NP-hard},\qquad \#\mathrm{EFM}\ \text{is}\ \#\mathrm{P}\text{-complete}.
$$

Membership in #P holds because a candidate support $S$ is the support of an elementary mode exactly when the columns of $N$ indexed by $S$ have a one-dimensional kernel spanned by a vector with all entries of $S$ strictly positive, which is checked by a rank computation and the sign pattern of the kernel generator; hardness is by the source's reductions. Hardness for the all-irreversible class implies hardness for inputs that also allow reversible reactions.

## Depends on

None.

## Proof depends on

- [Support of an elementary mode determines it up to scaling](../../../../Biology/systems-biology/metabolic-networks/elementary-flux-modes/support-of-an-elementary-mode-determines-it-up-to-scaling.md)
- [The permanent is #P-complete (Valiant)](../../../../TheoryOfComputation/counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Flux cones, elementary flux modes and their support characterization.
2. Polynomial-time verification of elementary modes; membership in #P.
3. Reduction establishing NP-hardness of the shortest elementary mode.
4. Reduction establishing #P-hardness of counting elementary modes.

## Sources

- [V. Acuna, F. Chierichetti, V. Lacroix, A. Marchetti-Spaccamela, M.-F. Sagot and L. Stougie, *Modes and cuts in metabolic networks: complexity and algorithms*, BioSystems 95(1) (2009), 51-60.](https://doi.org/10.1016/j.biosystems.2008.06.015)
