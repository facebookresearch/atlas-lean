# Alessandrini's identity for conductivity Dirichlet-to-Neumann maps

Alessandrini's identity expresses the boundary difference $\langle (\Lambda_{\gamma_1} - \Lambda_{\gamma_2}) f_1, f_2 \rangle$ exactly as the interior weighted gradient integral $\int_\Omega (\gamma_1 - \gamma_2) \nabla u_1 \cdot \nabla u_2\, dx$ for weak solutions $u_1, u_2$.

**Theorem (Alessandrini, 1988).** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $\gamma_1, \gamma_2 \in L^\infty(\Omega)$ be real-valued uniformly elliptic conductivities. For any boundary data $f_1, f_2 \in H^{1/2}(\partial\Omega)$, let $u_1, u_2 \in H^1(\Omega)$ be the unique weak solutions of $\nabla \cdot (\gamma_1 \nabla u_1) = 0$ with $u_1|_{\partial\Omega} = f_1$ and $\nabla \cdot (\gamma_2 \nabla u_2) = 0$ with $u_2|_{\partial\Omega} = f_2$. Then

$$
\bigl\langle (\Lambda_{\gamma_1} - \Lambda_{\gamma_2}) f_1, f_2 \bigr\rangle = \int_\Omega \bigl(\gamma_1(x) - \gamma_2(x)\bigr)\, \nabla u_1(x) \cdot \nabla u_2(x)\, dx.
$$

**Proof.** Because $u_2 \in H^1(\Omega)$ has trace $f_2$, the definition of $\Lambda_{\gamma_1}$ gives $\langle \Lambda_{\gamma_1} f_1, f_2 \rangle = \int_\Omega \gamma_1 \nabla u_1 \cdot \nabla u_2\, dx$. Similarly, by symmetry of $\Lambda_{\gamma_2}$ and because $u_1$ has trace $f_1$, $\langle \Lambda_{\gamma_2} f_1, f_2 \rangle = \langle \Lambda_{\gamma_2} f_2, f_1 \rangle = \int_\Omega \gamma_2 \nabla u_2 \cdot \nabla u_1\, dx$. Subtracting the two identities yields Alessandrini's identity.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Proof depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Sources

- G. Alessandrini, [*Stable determination of conductivity by boundary measurements*](https://doi.org/10.1080/00036818808839730), Appl. Anal. 27(1–3) (1988), 153–172: Lemma 1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2, Equation (6).
