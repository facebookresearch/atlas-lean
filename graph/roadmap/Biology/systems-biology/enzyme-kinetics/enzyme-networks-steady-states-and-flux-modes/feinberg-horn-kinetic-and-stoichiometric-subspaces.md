# Feinberg-Horn theorem: the kinetic and stoichiometric subspaces of a mass-action network coincide when each linkage class has one terminal strong linkage class

For a mass-action reaction network, the kinetic subspace spanned by the values of the species formation rate coincides with the stoichiometric subspace for all rate constants when each linkage class has exactly one terminal strong linkage class.

Let a reaction network have complexes $y_1,\dots,y_c\in\mathbb Z_{\ge0}^n$ and reactions $y\to y'$, with stoichiometric subspace $\mathcal S=\operatorname{span}\{y'-y\}$. For positive rate constants $k$, let $f_k(x)=\sum_{y\to y'}k_{y\to y'}x^{y}(y'-y)$ and let the kinetic subspace be $\mathcal K_k=\operatorname{span}\{f_k(x):x\in(0,\infty)^n\}\subseteq\mathcal S$. Let $\ell$ be the number of linkage classes and $t$ the number of terminal strong linkage classes of the reaction graph.

**Theorem (Feinberg and Horn, 1977).** Under the hypotheses above, if $t=\ell$, that is, each linkage class contains exactly one terminal strong linkage class (as for weakly reversible networks), then $\mathcal K_k=\mathcal S$ for every choice of positive rate constants:

$$
t=\ell\ \implies\ \mathcal K_k=\mathcal S\quad\text{for all}\ k\in(0,\infty)^{\mathcal R}.
$$

When some linkage class has more than one terminal strong linkage class, $\mathcal K_k$ can be a proper subspace of $\mathcal S$ for some rate constants, so trajectories may be confined to affine sets smaller than stoichiometric classes.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stoichiometric subspace, kinetic subspace, linkage classes and terminal strong linkage classes.
2. Factorization $f_k(x)=Y A_k\Psi(x)$ with complex matrix $Y$, Laplacian $A_k$ and monomial vector $\Psi$.
3. Kernel and image of the Laplacian of a graph with one terminal class per component (matrix-tree theorem).
4. Proof of coincidence and examples where the subspaces differ.

## Sources

- [M. Feinberg and F. J. M. Horn, *Chemical mechanism structure and the coincidence of the stoichiometric and kinetic subspaces*, Archive for Rational Mechanics and Analysis 66(1) (1977), 83-97.](https://doi.org/10.1007/BF00250853)
