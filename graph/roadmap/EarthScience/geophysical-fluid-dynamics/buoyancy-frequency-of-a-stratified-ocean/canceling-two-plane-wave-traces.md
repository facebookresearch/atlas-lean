# Cancellation of two plane-wave normal velocities on a line

In the $(x,z)$ plane take a unit tangent $\tau=(\tau_x,\tau_z)$ and normal $\mathbf n=(-\tau_z,\tau_x)$. For $j=1,2$ let

$$
\psi_j=\operatorname{Re}\big(a_j e^{i(\mathbf k_j\cdot(x,z)-\omega_j t)}\big),\qquad
\mathbf u_j=(-\partial_z\psi_j,\partial_x\psi_j),
$$

with $a_j\in\mathbb C\setminus\{0\}$, $\omega_j>0$ and $\mathbf k_j\in\mathbb R^2$. Put $q_j=\mathbf k_j\cdot\tau$ and suppose $q_1\ne0$. The sum of the normal velocities on the line $(x,z)=s\tau$ is zero for all real $s,t$ if and only if

$$
\omega_2=\omega_1,\qquad q_2=q_1,\qquad a_2=-a_1.
$$

The peak speed of wave $j$ alone at any fixed position is $|a_j|\,|\mathbf k_j|$. Thus for canceling traces the ratio of peak speeds is the ratio of wavenumbers.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- The Euclidean scalar product, norm and rotation through a right angle in the plane.

## Proof depends on

- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- The sine and cosine components of a complex exponential at real phase.

## Expansion

Check the source for the streamfunction convention. Use the time equation of each nonzero trace to match the positive frequencies, then recover the complex amplitude at each wall point.

## Sources

- D. Varma, M. Mathur and T. Dauxois, *Instabilities in internal gravity waves*, Mathematics in Engineering 5(1) (2023), for the plane-wave model.
