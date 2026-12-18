# Dalgarno-Stewart Interchange Theorem

For two Hermitian perturbations of a simple eigenvalue, the mixed second-order energy can be computed from the first-order response to either perturbation alone.

Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, let $H_0$, $V$ and $W$ be Hermitian operators on $\mathcal{H}$, and let $E_0$ be a simple eigenvalue of $H_0$ with normalized eigenvector $\psi_0$. Let $Q = 1 - |\psi_0\rangle\langle\psi_0|$ and let $R_0$ be the reduced resolvent, the operator equal to $(H_0 - E_0)^{-1}$ on the range of $Q$ and to $0$ on $\psi_0$. Define the first-order wave functions

$$
\psi_V^{(1)} = -R_0 V \psi_0, \qquad \psi_W^{(1)} = -R_0 W \psi_0,
$$

which are the unique solutions orthogonal to $\psi_0$ of $(H_0 - E_0)\psi_V^{(1)} = -(V - \langle \psi_0 | V | \psi_0 \rangle)\psi_0$ and the analogous equation for $W$. For real $(\lambda, \mu)$ near $(0,0)$ let $E(\lambda, \mu)$ be the real-analytic eigenvalue branch of $H_0 + \lambda V + \mu W$ with $E(0,0) = E_0$, and let $E^{(1,1)} = \partial_\lambda \partial_\mu E(0,0)$.

**Theorem.** The following identities hold:

$$
\langle \psi_0 | V | \psi_W^{(1)} \rangle = \overline{\langle \psi_0 | W | \psi_V^{(1)} \rangle}, \qquad E^{(1,1)} = 2 \, \mathrm{Re} \langle \psi_0 | V | \psi_W^{(1)} \rangle = 2 \, \mathrm{Re} \langle \psi_0 | W | \psi_V^{(1)} \rangle .
$$

Moreover $E^{(1,1)}$ equals the first-order change of the expectation value of $W$ under $V$: $E^{(1,1)} = \frac{d}{d\lambda} \langle W \rangle_\lambda \big|_{\lambda = 0}$, where $\langle W \rangle_\lambda$ is the expectation value of $W$ in the normalized eigenvector of $H_0 + \lambda V$ for the branch through $E_0$. If $H_0$, $V$, $W$ and $\psi_0$ are real, then $E^{(1,1)} = 2\langle \psi_0 | V | \psi_W^{(1)} \rangle = 2\langle \psi_0 | W | \psi_V^{(1)} \rangle$. Thus the mixed second-order energy requires only one first-order response equation, for whichever perturbation is more convenient.

## Context

The interchange theorem is the prototype of response-theory economy: a second-order property coupling a perturbation of interest with many others, such as one field with all nuclear displacements, is obtained from a single response solve. Its Lagrangian generalizations underlie the Z-vector technique for analytic derivatives.

## Depends on

None.

## Proof depends on

None.

## Expansion

Both sides reduce to the reduced-resolvent sums $-\langle \psi_0 | V R_0 W | \psi_0 \rangle$ and $-\langle \psi_0 | W R_0 V | \psi_0 \rangle$, which are complex conjugates because $R_0$, $V$ and $W$ are Hermitian. Second-order Rayleigh-Schrodinger theory for the two-parameter family gives the mixed coefficient as the sum of these two terms. The expectation-value form follows from the Hellmann-Feynman identity $\partial_\mu E = \langle W \rangle_{\lambda,\mu}$ along the simple branch, differentiated in $\lambda$. The prerequisites for a fully rigorous proof are analytic perturbation theory of a simple eigenvalue in two real parameters, the reduced resolvent and its Hermiticity, second-order Rayleigh-Schrodinger formulas, and the Hellmann-Feynman theorem for normalized eigenvector branches.

## Sources

- [A. Dalgarno and A. L. Stewart, On the perturbation theory of small disturbances, Proc. R. Soc. Lond. A 238 (1956) 269-275](https://doi.org/10.1098/rspa.1956.0219)
