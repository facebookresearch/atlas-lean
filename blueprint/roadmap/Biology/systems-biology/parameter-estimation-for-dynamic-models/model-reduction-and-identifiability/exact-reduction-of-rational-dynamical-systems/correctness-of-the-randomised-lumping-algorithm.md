# Correctness of the randomised lumping algorithm

This page concerns a randomised evaluation–interpolation algorithm. For an ODE system with rational right-hand side and given linear observables, it computes a constrained linear lumping of minimal dimension. The page asks how likely the algorithm's output is to be correct.

**Setting.** Consider $\dot{\mathbf x} = \mathbf f(\mathbf x)$, $\mathbf x \in \mathbb{R}^n$, with rational right-hand side $\mathbf f \in \mathbb{R}(\mathbf x)^n$. Here $\mathbb{R}(\mathbf x)$ is the set of rational functions in $\mathbf x$ with real coefficients. A linear map $\mathbf y = L\mathbf x$ with $L \in \mathbb{R}^{m \times n}$ of rank $m$ is a **lumping** of dimension $m$ if there are rational functions $g_1,\dots,g_m \in \mathbb{R}(\mathbf y)$ with

$$L\,\mathbf f(\mathbf x) = \mathbf g(L\mathbf x),$$

so the macro-variables $\mathbf y$ obey the self-contained system $\dot{\mathbf y} = \mathbf g(\mathbf y)$, where $\mathbf g = (g_1,\dots,g_m)^T$. Given observables $\mathbf x_{\mathrm{obs}} = M\mathbf x$ ($M \in \mathbb{R}^{p \times n}$), a lumping is **constrained** if every observable is a linear combination of the entries of $\mathbf y$. The **minimal constrained lumping** is the constrained lumping of minimal dimension. Let $J(\mathbf x) = (\partial f_i/\partial x_j)_{i,j}$ be the Jacobian matrix of $\mathbf f$, and write $J(\mathbf x) = \sum_k J_k\,m_k(\mathbf x)$ with constant matrices $J_k$ and linearly independent rational functions $m_k$. For a matrix $A$, $\mathrm{rowspan}(A)$ is the space spanned by its rows.

Given $\mathbf f$, $M$ and a prescribed $\varepsilon$, the algorithm proceeds as follows:

1. It computes $J(\mathbf x)$.
2. It samples points $\mathbf x_1,\dots,\mathbf x_s \in \mathbb{Q}^n$ with a sampling routine. With probability at least $1 - \varepsilon$, the values $J(\mathbf x_1),\dots,J(\mathbf x_s)$ span the space spanned by all values of $J$ where $J$ is well-defined.
3. It computes the smallest subspace $V$ containing $\mathrm{rowspan}(M)$ and invariant under right multiplication by $J(\mathbf x_1),\dots,J(\mathbf x_s)$.
4. It returns the matrix $L$ whose rows are a basis of $V$.

"With probability" means that, for a fixed input, the probability is taken over the random choices the algorithm makes.

**Proposition.** Let the evaluation points $\mathbf x_1,\dots,\mathbf x_s$ be sampled as in step 2 of the algorithm above. An evaluation–interpolation algorithm that samples such points returns the minimal constrained lumping with probability at least $1 - \varepsilon$, for any prescribed $\varepsilon > 0$.

## Proof sketch

For polynomial dynamics (the earlier CLUE algorithm) the coefficient matrices $J_k$ can be read off from the monomial expansion. For rational dynamics the paper works with evaluations of the Jacobian at sampled points instead. The method can find reductions that embedding the rational system into a larger polynomial one misses, as in models of Michaelis–Menten kinetics with competing substrates and of nerve growth factor signalling.

## Sources

- Antonio Jiménez-Pastor, Joshua Paul Jacob and Gleb Pogudin, "Exact Linear Reduction for Rational Dynamical Systems", in *Lecture Notes in Computer Science*, Springer International Publishing, 2022, 198–216, <https://doi.org/10.1007/978-3-031-15034-0_10>. Preprint version: arXiv:2201.13373 (2022), Section 3.2, the Proposition after Algorithm 3 (correctness of Algorithm 3), <https://doi.org/10.48550/arXiv.2201.13373>.
