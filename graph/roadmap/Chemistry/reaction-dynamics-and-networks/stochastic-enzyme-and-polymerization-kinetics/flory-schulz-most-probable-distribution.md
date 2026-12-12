# Flory–Schulz Most-Probable Molecular-Weight Distribution

In ideal linear step-growth polymerization at extent of reaction $p$, chain lengths follow a geometric law: the number fraction of $x$-mers is $(1-p)p^{x-1}$, so the number- and weight-average degrees of polymerization are $1/(1-p)$ and $(1+p)/(1-p)$, and the dispersity $1+p$ tends to 2.

Model. Bifunctional monomers $\mathrm{A{-}B}$ (or a stoichiometric mixture of $\mathrm{A{-}A}$ and $\mathrm{B{-}B}$) react only by forming bonds between distinct molecules, so every molecule is a linear chain and no rings form. The extent of reaction $p \in [0,1)$ is the fraction of functional groups of one kind that have reacted, and the equal-reactivity hypothesis states that, at the given $p$, each group has reacted independently with probability $p$, regardless of the size of the molecule carrying it. Equivalently, reading a chain from its unreacted end, each successive linkage is present independently with probability $p$.

Theorem. Under these hypotheses, for every integer $x \ge 1$ the number fraction $n_x$ of molecules that are $x$-mers and the weight fraction $w_x$ of monomer units contained in $x$-mers are

$$
n_x = (1-p)\, p^{x-1}, \qquad w_x = x\,(1-p)^2\, p^{x-1},
$$

with $\sum_{x \ge 1} n_x = \sum_{x \ge 1} w_x = 1$. Consequently the number-average and weight-average degrees of polymerization are

$$
X_n = \sum_{x \ge 1} x\, n_x = \frac{1}{1-p}, \qquad X_w = \sum_{x \ge 1} x\, w_x = \frac{1+p}{1-p},
$$

and the dispersity is $X_w / X_n = 1 + p$, which increases to $2$ as $p \to 1^{-}$.

## Context

The most-probable distribution is the reference molecular-weight distribution of condensation polymers such as polyesters and polyamides, and its limiting dispersity of 2 is the benchmark against which all other polymerization mechanisms are compared.

## Depends on

None.

## Proof depends on

None.

## Expansion

A chain is an $x$-mer exactly when, starting from an unreacted end, $x-1$ consecutive linkages are present and the next is absent, which has probability $p^{x-1}(1-p)$; this is the geometric law for $n_x$. The weight fraction is $w_x = x n_x / \sum_y y n_y$, and the moments follow from the power-series identities $\sum_{x \ge 1} x p^{x-1} = (1-p)^{-2}$ and $\sum_{x \ge 1} x^2 p^{x-1} = (1+p)(1-p)^{-3}$, valid for $0 \le p < 1$. A consistency check is that the number of molecules equals $N_0(1-p)$ for $N_0$ initial monomers because each bond reduces the molecule count by one. Prerequisites are the geometric distribution and its first two moments, convergence of the relevant power series on $[0,1)$, and a precise probabilistic model of the equal-reactivity, no-cyclization assumption.

## Sources

- P. J. Flory, Molecular size distribution in linear condensation polymers, J. Am. Chem. Soc. 58 (1936) 1877–1885. [doi:10.1021/ja01301a016](https://doi.org/10.1021/ja01301a016)
