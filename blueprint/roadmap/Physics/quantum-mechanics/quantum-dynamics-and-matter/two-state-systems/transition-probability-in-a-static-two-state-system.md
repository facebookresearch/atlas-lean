# Transition probability in a time-independent two-state system

Under a constant Hermitian $2\times2$ Hamiltonian, a system started in the first base state is found in the second with a probability that oscillates as a squared sine at half the Bohr frequency of the two levels, with amplitude set by the off-diagonal element.

**Theorem.** Let $\hbar>0$, let $e_1,e_2$ be the standard basis of $\mathbb C^2$, and let

$$
H=\begin{pmatrix}H_{11}&H_{12}\\ \overline{H_{12}}&H_{22}\end{pmatrix},\qquad H_{11},H_{22}\in\mathbb R,\quad H_{12}\in\mathbb C .
$$

Let $c(t)=e^{-iHt/\hbar}e_1$ for $t\in\mathbb R$, the unique solution of $i\hbar\,\dot c=Hc$ with $c(0)=e_1$, and put

$$
D=\sqrt{(H_{11}-H_{22})^2+4|H_{12}|^2}\ \ge 0 .
$$

Then the eigenvalues of $H$ are $E_\pm=\tfrac12(H_{11}+H_{22})\pm\tfrac12D$, so $D=E_+-E_-$, and for every $t\in\mathbb R$

$$
|c_2(t)|^2=\frac{4|H_{12}|^2}{D^2}\,\sin^2\!\Big(\frac{Dt}{2\hbar}\Big)\quad\text{if }D>0,\qquad |c_2(t)|^2=0\quad\text{if }D=0,
$$

and $|c_1(t)|^2=1-|c_2(t)|^2$. The case $D=0$ is exactly the case $H=H_{11}I$.

For the ammonia molecule as Feynman models it, $H_{11}=H_{22}=E_0$ and $H_{12}=-A$ with $A$ real; then $D=2|A|$ and the molecule, started in the first configuration, is in the second with probability $\sin^2(At/\hbar)$. A constant field that shifts the two diagonal entries apart (Feynman's molecule in a static electric field) lowers the maximum transfer probability to $4|H_{12}|^2/D^2<1$.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Spin-one-half rotation operators](../spin-half-rotations/spin-half-rotation-operator.md)

## Expansion

Write $H=aI+b\cdot\sigma$ with the Pauli matrices $\sigma_1,\sigma_2,\sigma_3$, $a=\tfrac12(H_{11}+H_{22})$ and $b=(\operatorname{Re}H_{12},-\operatorname{Im}H_{12},\tfrac12(H_{11}-H_{22}))\in\mathbb R^3$, so that $|b|=D/2$. The eigenvalues of $b\cdot\sigma$ are $\pm|b|$, which gives $E_\pm$. If $D>0$, put $n=b/|b|$; since $aI$ commutes with $b\cdot\sigma$,

$$
e^{-iHt/\hbar}=e^{-iat/\hbar}\Big(\cos\frac{Dt}{2\hbar}\,I-i\sin\frac{Dt}{2\hbar}\,n\cdot\sigma\Big)
$$

by the closed form of the spin-one-half rotation operator with angle $Dt/\hbar$. The second entry of the first column is $-ie^{-iat/\hbar}\sin(Dt/2\hbar)(n_1+in_2)$, and $n_1^2+n_2^2=|H_{12}|^2/|b|^2=4|H_{12}|^2/D^2$. If $D=0$ the propagator is the scalar $e^{-iH_{11}t/\hbar}$. Unitarity of the propagator gives $|c_1|^2+|c_2|^2=1$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 8-6, Sections 9-1 and 9-2, and Section 11-3 ([official online edition](https://www.feynmanlectures.caltech.edu/III_08.html#Ch8-S6)); the source derives the stationary states and the oscillation for the ammonia molecule and solves the general two-state equations with the Pauli matrices.
