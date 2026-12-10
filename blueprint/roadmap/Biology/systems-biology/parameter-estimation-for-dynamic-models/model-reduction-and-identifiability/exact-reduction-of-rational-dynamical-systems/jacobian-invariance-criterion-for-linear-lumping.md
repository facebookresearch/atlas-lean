# Jacobian-invariance criterion for linear lumping

This page asks when a linear change of variables of an ODE system with rational right-hand side gives a self-contained system for the new variables. It answers through the Jacobian of the right-hand side, and says what this means for constrained lumpings of minimal dimension.

**Setting.** Consider $\dot{\mathbf x} = \mathbf f(\mathbf x)$, $\mathbf x \in \mathbb{R}^n$, with rational right-hand side $\mathbf f \in \mathbb{R}(\mathbf x)^n$ (e.g. Michaelis–Menten or Hill kinetics in a biochemical model). Here $\mathbb{R}(\mathbf x)$ is the set of rational functions in $\mathbf x$ with real coefficients. A linear map $\mathbf y = L\mathbf x$ with $L \in \mathbb{R}^{m \times n}$ of rank $m$ is a **lumping** of dimension $m$ if there are rational functions $g_1,\dots,g_m \in \mathbb{R}(\mathbf y)$ with

$$L\,\mathbf f(\mathbf x) = \mathbf g(L\mathbf x),$$

so the macro-variables $\mathbf y$ obey the self-contained system $\dot{\mathbf y} = \mathbf g(\mathbf y)$, where $\mathbf g = (g_1,\dots,g_m)^T$. Given observables $\mathbf x_{\mathrm{obs}} = M\mathbf x$ ($M \in \mathbb{R}^{p \times n}$), a lumping is **constrained** if every observable is a linear combination of the entries of $\mathbf y$. Let $J(\mathbf x) = (\partial f_i/\partial x_j)_{i,j}$ be the Jacobian matrix of $\mathbf f$. Its domain is the set of points $\mathbf x$ at which it is well-defined. For a matrix $A$ with $n$ columns, $\mathrm{rowspan}(A) \subseteq \mathbb{R}^{1 \times n}$ is the space spanned by its rows. Write $J(\mathbf x) = \sum_k J_k\,m_k(\mathbf x)$ with constant matrices $J_k \in \mathbb{R}^{n \times n}$ and linearly independent rational functions $m_k$.

**Lemma.** With $J(\mathbf x)$ the Jacobian of $\mathbf f$, $L$ is a lumping iff the row space of $L$ is invariant under right multiplication by $J(\mathbf x)$ for every $\mathbf x$ in the domain, i.e. $\mathrm{rowspan}(L\,J(\mathbf x)) \subseteq \mathrm{rowspan}(L)$ for all $\mathbf x$. The same holds when the matrices $J(\mathbf x)$ are replaced by any set of matrices that spans the space spanned by the values of $J$. Examples are the constant matrices $J_k$, or $J(\mathbf x_1),\dots,J(\mathbf x_s)$ for sufficiently many generic evaluation points $\mathbf x_1,\dots,\mathbf x_s$. Consequently the constrained lumping of minimal dimension is unique: its row space is the smallest subspace containing the rows of $M$ and invariant under all $J(\mathbf x)$. Equivalently, it is the smallest subspace containing $\mathrm{rowspan}(M)$ and invariant under the $J_k$.

## Proof sketch

Differentiating $L\mathbf f(\mathbf x) = \mathbf g(L\mathbf x)$ gives $L J(\mathbf x) = J_{\mathbf g}(L\mathbf x)\,L$, so each row of $LJ(\mathbf x)$ is a combination of rows of $L$. Conversely, invariance makes $L\mathbf f$ constant along the fibres of $L$, so it factors through $L\mathbf x$. Invariance under a family of matrices is closed under intersection, which gives a unique minimal subspace. This subspace is computable by repeatedly multiplying the current basis by the matrices and orthogonalising until the dimension stabilises. For polynomial dynamics (the earlier CLUE algorithm) the coefficient matrices $J_k$ can be read off from the monomial expansion.

## Sources

- Antonio Jiménez-Pastor, Joshua Paul Jacob and Gleb Pogudin, "Exact Linear Reduction for Rational Dynamical Systems", in *Lecture Notes in Computer Science*, Springer International Publishing, 2022, 198–216, <https://doi.org/10.1007/978-3-031-15034-0_10>. Preprint version: arXiv:2201.13373 (2022), Section 3, Lemma (lem:gen_invariant), proved in the Appendix, <https://doi.org/10.48550/arXiv.2201.13373>.
