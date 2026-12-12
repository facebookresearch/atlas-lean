# Equivalence of SHAKE and RATTLE Position Sequences

Started from consistent data, SHAKE and RATTLE generate the same positions; RATTLE momenta are the SHAKE central-difference momenta projected onto the constraint tangent space, so SHAKE positions inherit RATTLE's symplectic second-order accuracy.

Use the notation of [Symplecticity and Reversibility of RATTLE for Holonomic Constraints](rattle-symplectic-constraints.md): mass matrix $M$, potential $U$, constraints $g$ with full-rank Jacobian $G$, constrained phase space $T^*\mathcal Q$ and RATTLE map $\Phi_h$. SHAKE is the two-step scheme

$$
q_{n+1}-2q_n+q_{n-1}=-h^2M^{-1}\bigl(\nabla U(q_n)+G(q_n)^{\mathsf T}\Lambda_n\bigr),\qquad g(q_{n+1})=0,
$$

where $\Lambda_n\in\mathbb{R}^m$ is chosen as the locally unique solution branch that is continuous at $h=0$.

Theorem. Let $(q_0,p_0)\in T^*\mathcal Q$, let $(q_n,p_n)=\Phi_h^n(q_0,p_0)$ be the RATTLE orbit for $0\le n\le n_{\max}$, all lying in a compact $K$ with $|h|\le h_0(K)$, and start SHAKE from $(q_0,q_1)$. Then the SHAKE iterates exist and equal the RATTLE positions $q_n$ for $0\le n\le n_{\max}$, with $\Lambda_n=(\mu_{n-1}+\lambda_n)/2$. Moreover, for $1\le n<n_{\max}$ the RATTLE momentum is the projection of the SHAKE central-difference momentum,

$$
p_n=P(q_n)\,M\,\frac{q_{n+1}-q_{n-1}}{2h},\qquad P(q)=I-G(q)^{\mathsf T}\bigl(G(q)M^{-1}G(q)^{\mathsf T}\bigr)^{-1}G(q)M^{-1}.
$$

In particular the SHAKE positions are the position components of a symplectic, symmetric map of $T^*\mathcal Q$, and their global error on bounded time intervals is $O(h^2)$.

## Context

SHAKE is the original bond-constraint algorithm of molecular dynamics. This equivalence justifies its use in long simulations: its geometric properties are those of RATTLE, which differs only in how velocities are reported.

## Depends on

- [Symplecticity and Reversibility of RATTLE for Holonomic Constraints](rattle-symplectic-constraints.md)

## Proof depends on

- [Symplecticity and Reversibility of RATTLE for Holonomic Constraints](rattle-symplectic-constraints.md)

## Expansion

From RATTLE, $p_{n+1/2}=M(q_{n+1}-q_n)/h$; adding the second half-kick of step $n-1$ and the first half-kick of step $n$ gives $p_{n+1/2}-p_{n-1/2}=-h(\nabla U(q_n)+G(q_n)^{\mathsf T}(\mu_{n-1}+\lambda_n)/2)$, which is the SHAKE recursion. Local uniqueness of the SHAKE multiplier (implicit function theorem near $h=0$) then identifies the two position sequences by induction. Averaging the two half-kicks gives $p_n=M(q_{n+1}-q_{n-1})/(2h)+\tfrac h4G(q_n)^{\mathsf T}(\lambda_n-\mu_{n-1})$, and the hidden constraint $G(q_n)M^{-1}p_n=0$ identifies $p_n$ as the stated oblique projection. The geometric conclusions are then inherited from RATTLE; the needed sub-lemmas are the local uniqueness of the SHAKE solution branch and the characterization of $P(q)$ as the projection onto $\ker(G(q)M^{-1})$ along $\operatorname{range}G(q)^{\mathsf T}$.

## Sources

- J.-P. Ryckaert, G. Ciccotti, H. J. C. Berendsen, Numerical integration of the cartesian equations of motion of a system with constraints: molecular dynamics of n-alkanes, J. Comput. Phys. 23 (1977) 327-341. [doi:10.1016/0021-9991(77)90098-5](https://doi.org/10.1016/0021-9991%2877%2990098-5)
- B. J. Leimkuhler, R. D. Skeel, Symplectic numerical integrators in constrained Hamiltonian systems, J. Comput. Phys. 112 (1994) 117-125. [doi:10.1006/jcph.1994.1085](https://doi.org/10.1006/jcph.1994.1085)
