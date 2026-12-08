# Degenerate first-order Rayleigh–Schrödinger perturbation theory

For a Hermitian family $H(\lambda) = H_0 + \lambda V$ on a finite-dimensional Hilbert space and a $g$-fold degenerate eigenspace $\mathcal{E}_0$ of $H_0$ with orthogonal projection $P_0$, the first-order energy shifts are the eigenvalues of the secular operator $P_0 V P_0|_{\mathcal{E}_0}$.

**Theorem.** Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, let $H_0, V : \mathcal{H} \to \mathcal{H}$ be Hermitian linear operators, and set $H(\lambda) = H_0 + \lambda V$ for $\lambda \in \mathbb{R}$. Let $E_0 \in \mathbb{R}$ be an eigenvalue of $H_0$ with $g$-dimensional eigenspace $\mathcal{E}_0 = \ker(H_0 - E_0 I)$ ($g \ge 1$) and orthogonal projection $P_0 : \mathcal{H} \to \mathcal{E}_0$.

**1. Secular equation.** Let $W = P_0 V P_0|_{\mathcal{E}_0} : \mathcal{E}_0 \to \mathcal{E}_0$ be the compressed Hermitian perturbation operator, with real eigenvalues $E_1^{(1)} \le \dots \le E_g^{(1)}$ (counting multiplicity). Then there exists $\varepsilon>0$ such that the eigenvalue branches $E_\alpha(\lambda)$ and their corresponding eigenvector branches $|\psi_\alpha(\lambda)\rangle$ ($1\leq\alpha\leq g$) can both be chosen real-analytic on $(-\varepsilon,\varepsilon)$, with the eigenvectors orthonormal at each $\lambda$ in that interval, satisfying

$$
E_\alpha(\lambda) = E_0 + \lambda E_\alpha^{(1)} + O(\lambda^2), \qquad P_0 V |\psi_\alpha(0)\rangle = E_\alpha^{(1)} |\psi_\alpha(0)\rangle,
$$

where $|\psi_\alpha(0)\rangle \in \mathcal{E}_0$ form an orthonormal eigenbasis of $W$ (the **good zeroth-order basis**).

**2. Lifting of degeneracy.** Write $s_\alpha=E_\alpha^{(1)}$. If $s_\alpha$ is simple, its normalized eigenvector in $\mathcal E_0$ is unique up to a unit complex phase. There is a $0<\delta\leq\varepsilon$ such that for every $\beta\ne\alpha$ in this family, $s_\beta\ne s_\alpha$ and $|E_\alpha(\lambda)-E_\beta(\lambda)|\geq\tfrac12|s_\alpha-s_\beta|\,|\lambda|>0$ whenever $0<|\lambda|<\delta$. In every orthonormal basis $(\phi_a)_{a=1}^g$ of $\mathcal E_0$ and for every $z\in\mathbb C$, $\det(\langle\phi_a|V|\phi_b\rangle-z\delta_{ab})=\prod_{\alpha=1}^g(s_\alpha-z)$, with shifts repeated according to multiplicity.

## Sources

- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed. (Springer, 1976), Chapter II, Sections 6.1–6.2, [doi.org](https://doi.org/10.1007/978-3-642-66282-9).
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.2, [doi.org](https://doi.org/10.1017/9781108587280).
