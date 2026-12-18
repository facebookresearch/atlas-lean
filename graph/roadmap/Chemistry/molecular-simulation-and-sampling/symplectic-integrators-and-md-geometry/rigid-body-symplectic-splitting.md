# Symplectic Splitting for Rigid-Body Molecular Dynamics

Splitting the rigid-body kinetic energy into rotations about single body axes and composing their exact flows with potential kicks yields an explicit rigid-molecule integrator that is symplectic, time-reversible, second-order and keeps rotation matrices exactly orthogonal.

Consider one rigid molecule (several are handled componentwise) with centre of mass $x\in\mathbb{R}^3$, momentum $p$, total mass $m>0$, orientation $Q\in SO(3)$, body angular momentum $\pi\in\mathbb{R}^3$ and principal moments $I_1,I_2,I_3>0$. The phase space is $T^*\mathbb{R}^3\times T^*SO(3)\cong\mathbb{R}^3\times\mathbb{R}^3\times SO(3)\times\mathbb{R}^3$ (left trivialization) with its canonical symplectic form, and

$$
H=\frac{\|p\|^2}{2m}+\sum_{k=1}^{3}T_k(\pi)+V(x,Q),\qquad T_k(\pi)=\frac{\pi_k^2}{2I_k},
$$

with $V$ smooth. Let $R_k(\theta)$ be the rotation by angle $\theta$ about the $k$-th coordinate axis and define the body torque $\tau(x,Q)$ by $\tau\cdot\xi=-\frac{d}{ds}V\bigl(x,Q\exp(s\hat\xi)\bigr)\big|_{s=0}$, where $\hat\xi$ is the skew matrix of $\xi$. The exact flows of the pieces are explicit: the flow of $V$ for time $t$ maps $(p,\pi)\mapsto(p-t\nabla_xV,\ \pi+t\tau)$ with $x,Q$ fixed; the flow of $\|p\|^2/(2m)$ maps $x\mapsto x+tp/m$; and the flow of $T_k$ maps $Q\mapsto QR_k(\theta)$ and $\pi\mapsto R_k(\theta)^{\mathsf T}\pi$ with $\theta=t\pi_k/I_k$ (note $\pi_k$ is unchanged). Writing $\phi^{G}_t$ for the flow of $G$, the integrator is

$$
\Psi_h=\phi^{V}_{h/2}\circ\phi^{\|p\|^2/2m}_{h}\circ\phi^{T_1}_{h/2}\circ\phi^{T_2}_{h/2}\circ\phi^{T_3}_{h}\circ\phi^{T_2}_{h/2}\circ\phi^{T_1}_{h/2}\circ\phi^{V}_{h/2}.
$$

Theorem. For every $h\in\mathbb{R}$, $\Psi_h$ is an explicit smooth diffeomorphism of the phase space that (i) preserves the symplectic form, (ii) satisfies $\Psi_{-h}=\Psi_h^{-1}$ and $\rho\circ\Psi_h\circ\rho=\Psi_h^{-1}$ for $\rho(x,p,Q,\pi)=(x,-p,Q,-\pi)$, (iii) maps $SO(3)$ to itself exactly, so $Q^{\mathsf T}Q=I$ and $\det Q=1$ hold for all iterates (equivalently, unit quaternions stay unit), and (iv) has local error $O(h^3)$ locally uniformly.

## Context

This splitting (the basis of the NO_SQUISH family) is the standard geometric integrator for rigid water and other rigid-molecule models, avoiding the drift and renormalization artifacts of non-symplectic quaternion schemes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Verify that each displayed formula solves Hamilton's equations on the left-trivialized cotangent bundle, $\dot Q=Q\,\widehat{\partial_\pi G}$ and $\dot\pi=\pi\times\partial_\pi G-\mathbf d_QG$, for $G=V$, $\|p\|^2/(2m)$ and $T_k$; for $T_k$ this reduces to $\dot\pi=\pi\times(\pi_k/I_k)e_k$ and $\dot Q=Q(\pi_k/I_k)\hat e_k$. Symplecticity follows because exact Hamiltonian flows are symplectic and compositions preserve this. Reversibility follows from the palindromic arrangement, $\phi^G_{-t}=(\phi^G_t)^{-1}$, and $\rho\circ\phi^G_t\circ\rho=\phi^G_{-t}$ for each $G$, which holds since each piece is even in the momenta. Orthogonality is preserved since each factor multiplies $Q$ on the right by a rotation; second order follows from symmetry and consistency (each Hamiltonian's time fractions sum to $h$). Needed foundations are the left-trivialized Hamiltonian equations on $T^*SO(3)$ and the even-order lemma for symmetric methods.

## Sources

- A. Dullweber, B. Leimkuhler, R. McLachlan, Symplectic splitting methods for rigid body molecular dynamics, J. Chem. Phys. 107 (1997) 5840-5851. [doi:10.1063/1.474310](https://doi.org/10.1063/1.474310)
