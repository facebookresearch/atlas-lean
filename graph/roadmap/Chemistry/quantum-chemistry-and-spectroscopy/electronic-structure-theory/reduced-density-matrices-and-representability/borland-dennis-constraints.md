# Borland-Dennis Constraints for Three Fermions in Six Orbitals

For a pure state of three fermions in a six-dimensional one-particle space, the decreasingly ordered natural occupation numbers satisfy three pairing equalities and one inequality, and every ordered vector satisfying them is realized by some pure state.

Let $\Psi \in \bigwedge^3 \mathbb{C}^6$ with $\lVert \Psi \rVert = 1$, and let $\gamma$ be its one-particle reduced density matrix, the $6 \times 6$ Hermitian matrix with $\langle e_i, \gamma e_j \rangle = \langle \Psi, a_j^{\dagger} a_i \Psi \rangle$ for an orthonormal basis $(e_i)$, so that $0 \le \gamma \le 1$ and $\mathrm{Tr}\, \gamma = 3$. Let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_6$ be the eigenvalues of $\gamma$ (natural occupation numbers). Then:

(a) (necessity)

$$
\lambda_1 + \lambda_6 = \lambda_2 + \lambda_5 = \lambda_3 + \lambda_4 = 1 \qquad \text{and} \qquad \lambda_4 \le \lambda_5 + \lambda_6;
$$

(b) (sufficiency) conversely, for every $\lambda \in \mathbb{R}^6$ with $1 \ge \lambda_1 \ge \dots \ge \lambda_6 \ge 0$ satisfying the three equalities and the inequality in (a), there is a normalized $\Psi \in \bigwedge^3 \mathbb{C}^6$ whose natural occupation numbers are $\lambda_1, \dots, \lambda_6$.

## Context

The Borland-Dennis conditions were the first generalized Pauli constraints found beyond the Pauli bounds $0 \le \lambda_i \le 1$, showing that pure-state N-representability of the one-particle matrix imposes linear inequalities on the occupation numbers. They are the model case of the general constraints later classified by Klyachko and of the pinning phenomenon.

## Depends on

None.

## Proof depends on

None.

## Expansion

For sufficiency, take natural orbitals $e_1, \dots, e_6$ and $\Psi = \alpha\, e_1 \wedge e_2 \wedge e_3 + \beta\, e_1 \wedge e_4 \wedge e_5 + \gamma'\, e_2 \wedge e_4 \wedge e_6 + \delta\, e_3 \wedge e_5 \wedge e_6$; any two of these determinants differ in two orbitals, so the one-particle matrix is diagonal with entries $\alpha^2 + \beta^2, \alpha^2 + \gamma'^2, \alpha^2 + \delta^2, \beta^2 + \gamma'^2, \beta^2 + \delta^2, \gamma'^2 + \delta^2$. Choosing $\beta^2 = \frac{1}{2}(\lambda_4 + \lambda_5 - \lambda_6)$, $\gamma'^2 = \frac{1}{2}(\lambda_4 + \lambda_6 - \lambda_5)$, $\delta^2 = \frac{1}{2}(\lambda_5 + \lambda_6 - \lambda_4)$ and $\alpha^2 = 1 - \frac{1}{2}(\lambda_4 + \lambda_5 + \lambda_6)$ realizes $\lambda$, and all four are nonnegative under the hypotheses because $\lambda_4 \le \frac{1}{2}$. For necessity one shows that in a natural-orbital basis $\Psi$ is supported on the eight determinants containing exactly one orbital from each pair $\lbrace 1,6 \rbrace$, $\lbrace 2,5 \rbrace$, $\lbrace 3,4 \rbrace$, which yields the equalities, and then computes $\lambda_5 + \lambda_6 - \lambda_4$ as twice a sum of squared coefficients. Prerequisites are exterior powers of $\mathbb{C}^6$, one-particle reduced density matrices with natural-orbital bases, the normal-form reduction of three-fermion states under one-particle unitaries, and the explicit occupation computation.

## Sources

- [R. E. Borland and K. Dennis, The conditions on the one-matrix for three-body fermion wavefunctions with one-rank equal to six, J. Phys. B 5 (1972) 7-15](https://doi.org/10.1088/0022-3700/5/1/009)
