# QSVT implementation of the pseudoinverse

Singular value transformation by a bounded odd approximation of $\frac{\delta}{2x}$ implements $\frac{\delta}{2}A^+$ to accuracy $\varepsilon$ with $O(\frac{1}{\delta}\log\frac{1}{\varepsilon})$ uses of a projected unitary encoding of $A$.

Let $U$ be a unitary and $\Pi, \widetilde{\Pi}$ orthogonal projectors such that $A = \widetilde{\Pi} U \Pi = W\Sigma V^\dagger$ is a singular value decomposition, let $0 < \varepsilon \le \delta \le \frac{1}{2}$, and write $\Pi_{0,\ge\delta}$, $\widetilde{\Pi}_{0,\ge\delta}$ for the projectors onto the right and left singular vectors with singular value $0$ or at least $\delta$.

**Theorem.** (Gilyén–Su–Low–Wiebe 2019, full version arXiv:1806.01838v1, Theorem 41) There are $m = O\bigl(\frac{1}{\delta}\log\frac{1}{\varepsilon}\bigr)$ and an efficiently computable $\Phi \in \mathbb{R}^m$ such that

$$
\Bigl\|\bigl(\langle + | \otimes \Pi_{0,\ge\delta}\bigr) U_\Phi \bigl(| + \rangle \otimes \widetilde{\Pi}_{0,\ge\delta}\bigr) - \Pi_{0,\ge\delta}\Bigl(\frac{\delta}{2} A^+\Bigr)\widetilde{\Pi}_{0,\ge\delta}\Bigr\| \le \varepsilon,
$$

and $U_\Phi$ uses one ancilla qubit, $m$ uses of $U$ and $U^\dagger$, $m$ uses each of the projector-controlled NOT gates, and $m$ single-qubit gates. For comparison, Childs, Kothari and Somma (2017, Theorem 5) solve the quantum linear systems problem with $O(d\kappa\,\mathrm{poly}(\log(d\kappa/\varepsilon)))$ queries for $d$-sparse matrices of condition number $\kappa$, using variable-time amplitude amplification.

## Proof sketch

Apply singular value transformation to an odd polynomial that $\frac{\varepsilon}{3}$-approximates $\frac{\delta}{2x}$ away from $0$, multiplied by an even polynomial approximating a rectangle function that suppresses singular values below $\delta$.

## Depends on

- [Polynomial approximation of 1/x and QSVT quantum linear system solver](qsvt-matrix-inversion-polynomial-approximation.md)

## Proof depends on

- [Polynomial approximation of 1/x and QSVT quantum linear system solver](qsvt-matrix-inversion-polynomial-approximation.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 41). <https://doi.org/10.1145/3313276.3316366>
- A. M. Childs, R. Kothari and R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence on precision*, SIAM J. Comput. 46 (2017), 1920–1950, Theorem 5. <https://doi.org/10.1137/16M1087072>
