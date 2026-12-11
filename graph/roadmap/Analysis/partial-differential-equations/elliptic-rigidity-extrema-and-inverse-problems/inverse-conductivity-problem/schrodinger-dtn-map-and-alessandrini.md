# Schrödinger Dirichlet-to-Neumann map and Alessandrini identity

When $0$ is not a Dirichlet eigenvalue of $-\Delta + q$ for bounded potentials $q_1, q_2 \in L^\infty(\Omega)$, the difference of Schrödinger Dirichlet-to-Neumann maps pairs with boundary traces as $\langle (\Lambda_{q_1} - \Lambda_{q_2}) f_1, f_2 \rangle = \int_\Omega (q_1 - q_2) v_1 v_2\, dx$.

**Theorem.** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $q_1, q_2 \in L^\infty(\Omega)$ be real-valued (or complex-valued) potentials such that $0$ is not a Dirichlet eigenvalue of $-\Delta + q_j$ on $H_0^1(\Omega)$ ($j = 1, 2$). For each $f \in H^{1/2}(\partial\Omega)$, let $v_{j, f} \in H^1(\Omega)$ be the unique weak solution of $(-\Delta + q_j) v_{j, f} = 0$ with $v_{j, f}|_{\partial\Omega} = f$, and define $\Lambda_{q_j} : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ weakly by

$$
\langle \Lambda_{q_j} f, g \rangle := \int_\Omega \bigl(\nabla v_{j, f} \cdot \nabla w_g + q_j v_{j, f} w_g\bigr)\, dx \qquad \bigl(w_g \in H^1(\Omega),\ w_g|_{\partial\Omega} = g\bigr).
$$

Then $\Lambda_{q_j}$ is bounded and symmetric, and for any boundary data $f_1, f_2 \in H^{1/2}(\partial\Omega)$ with corresponding solutions $v_1 = v_{1, f_1}$ and $v_2 = v_{2, f_2}$,

$$
\bigl\langle (\Lambda_{q_1} - \Lambda_{q_2}) f_1, f_2 \bigr\rangle = \int_\Omega \bigl(q_1(x) - q_2(x)\bigr)\, v_1(x) v_2(x)\, dx.
$$

**Proof.** Taking $w_{f_2} = v_2$ in the definition of $\Lambda_{q_1}$ gives $\langle \Lambda_{q_1} f_1, f_2 \rangle = \int_\Omega (\nabla v_1 \cdot \nabla v_2 + q_1 v_1 v_2)\, dx$, while symmetry and $w_{f_1} = v_1$ give $\langle \Lambda_{q_2} f_1, f_2 \rangle = \langle \Lambda_{q_2} f_2, f_1 \rangle = \int_\Omega (\nabla v_2 \cdot \nabla v_1 + q_2 v_2 v_1)\, dx$. Subtracting the two integrals cancels $\int_\Omega \nabla v_1 \cdot \nabla v_2\, dx$ and yields the identity.

## Depends on

- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Proof depends on

- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
