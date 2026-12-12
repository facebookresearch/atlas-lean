# Baxter Commuting Transfer Matrices for the Eight-Vertex Model

Two zero-field eight-vertex models whose Boltzmann weights share Baxter's two invariants satisfy a star-triangle (Yang-Baxter) relation, and generically their row transfer matrices commute for every lattice width. This commuting family is the key to Baxter's exact solution.

For weights $w = (a, b, c, d) \in (0, \infty)^4$ let $R(w)$ be the operator on $\mathbb{C}^2 \otimes \mathbb{C}^2$ whose matrix in the basis $e_+ \otimes e_+, e_+ \otimes e_-, e_- \otimes e_+, e_- \otimes e_-$ is

$$
R(w) = \begin{pmatrix} a & 0 & 0 & d \\ 0 & b & c & 0 \\ 0 & c & b & 0 \\ d & 0 & 0 & a \end{pmatrix} .
$$

For $N \ge 1$, an auxiliary space $\mathbb{C}^2_{\mathrm{a}}$ and quantum spaces $\mathbb{C}^2_1, \dots, \mathbb{C}^2_N$, let $R_{\mathrm{a} j}(w)$ act as $R(w)$ on $\mathbb{C}^2_{\mathrm{a}} \otimes \mathbb{C}^2_j$, and define the row transfer matrix on $(\mathbb{C}^2)^{\otimes N}$ with periodic boundary conditions by

$$
T_N(w) = \operatorname{Tr}_{\mathrm{a}} \big( R_{\mathrm{a} N}(w) \cdots R_{\mathrm{a} 1}(w) \big) .
$$

Define Baxter's invariants

$$
\Delta(w) = \frac{a^2 + b^2 - c^2 - d^2}{2(ab + cd)}, \qquad \Gamma(w) = \frac{ab - cd}{ab + cd} .
$$

Let $w, w' \in (0, \infty)^4$ satisfy $\Delta(w) = \Delta(w')$ and $\Gamma(w) = \Gamma(w')$. Then there is $w'' \in \mathbb{C}^4 \setminus \{0\}$ such that, on $\mathbb{C}^2_{\mathrm{a}} \otimes \mathbb{C}^2_{\mathrm{b}} \otimes \mathbb{C}^2_j$,

$$
R_{\mathrm{a} \mathrm{b}}(w'') \, R_{\mathrm{a} j}(w) \, R_{\mathrm{b} j}(w') = R_{\mathrm{b} j}(w') \, R_{\mathrm{a} j}(w) \, R_{\mathrm{a} \mathrm{b}}(w'') .
$$

If moreover $R(w'')$ is invertible, which holds for generic weights, then $T_N(w) \, T_N(w') = T_N(w') \, T_N(w)$ for every $N \ge 1$.

## Context

Commuting transfer matrices turned the eight-vertex model, which contains the Ising model, ice-type hydrogen-bonded lattices and ferroelectric models as special cases, into an exactly solvable problem with continuously varying critical exponents. The Yang-Baxter relation found here became the organising principle of integrable lattice models and quantum groups.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing the local relation in components gives a finite system of bilinear equations for $w''$; Baxter showed that it has a nontrivial solution exactly when the two weight sets share $\Delta$ and $\Gamma$, which follows by eliminating $w''$ and identifying the resulting invariants. Multiplying the local relation along the row gives $R_{\mathrm{ab}}(w'') \, \mathcal{T}_{\mathrm{a}}(w) \, \mathcal{T}_{\mathrm{b}}(w') = \mathcal{T}_{\mathrm{b}}(w') \, \mathcal{T}_{\mathrm{a}}(w) \, R_{\mathrm{ab}}(w'')$ for the monodromy matrices $\mathcal{T}_{\mathrm{a}} = R_{\mathrm{a} N} \cdots R_{\mathrm{a} 1}$. When $R(w'')$ is invertible, conjugating by it and taking the trace over $\mathbb{C}^2_{\mathrm{a}} \otimes \mathbb{C}^2_{\mathrm{b}}$ yields $T_N(w) T_N(w') = T_N(w') T_N(w)$, since the partial trace of $\mathcal{T}_{\mathrm{a}} \mathcal{T}_{\mathrm{b}}$ is $T_N(w) T_N(w')$. Elliptic parametrisation of the weights with fixed invariants then produces a one-parameter commuting family satisfying functional equations that determine the free energy. Prerequisites are tensor-product operators with leg notation, partial traces and their cyclicity properties, and the algebraic elimination solving the star-triangle equations.

## Sources

- [R. J. Baxter, Partition function of the eight-vertex lattice model, Ann. Phys. 70 (1972) 193-228](https://doi.org/10.1016/0003-4916%2872%2990335-1)
