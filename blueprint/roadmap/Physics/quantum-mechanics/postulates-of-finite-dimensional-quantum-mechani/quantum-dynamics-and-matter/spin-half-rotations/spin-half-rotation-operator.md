# Spin-one-half rotation operators

The rotation operator of a spin one-half by an angle $\theta$ about a unit axis $n$ is $\cos(\theta/2)I-i\sin(\theta/2)\,n\cdot\sigma$; it is special unitary, a full turn gives $-I$, and only a double turn returns every spinor to itself.

**Theorem.** Let $\sigma_1,\sigma_2,\sigma_3$ be the Pauli matrices, let $n\in\mathbb R^3$ with $|n|=1$, write $n\cdot\sigma=n_1\sigma_1+n_2\sigma_2+n_3\sigma_3$, and for $\theta\in\mathbb R$ let $U_n(\theta)=\exp(-i\theta\,n\cdot\sigma/2)$, the matrix exponential. Then:

1. $U_n(\theta)=\cos(\theta/2)\,I-i\sin(\theta/2)\,n\cdot\sigma$.
2. $U_n(\theta)\in SU(2)$, $U_n(\theta)U_n(\varphi)=U_n(\theta+\varphi)$ and $U_n(\theta)^*=U_n(-\theta)$.
3. $U_n(2\pi)=-I$, and $U_n(\theta)=I$ if and only if $\theta\in4\pi\mathbb Z$.
4. For the coordinate axes, writing $U_k$ for $U_{e_k}$ and $c=\cos(\theta/2)$, $s=\sin(\theta/2)$:

$$
U_3(\theta)=\begin{pmatrix}e^{-i\theta/2}&0\\0&e^{i\theta/2}\end{pmatrix},\qquad U_2(\theta)=\begin{pmatrix}c&-s\\ s&c\end{pmatrix},\qquad U_1(\theta)=\begin{pmatrix}c&-is\\ -is&c\end{pmatrix}.
$$

Feynman's tables of amplitudes for spin one-half describe a rotation of the coordinate system rather than of the state; they are the entries of $U_n(-\theta)=U_n(\theta)^{-1}$ in the basis of spin up and spin down along the third axis. So his rotation by $\phi$ about the third axis multiplies the up amplitude by $e^{i\phi/2}$, and his rotation by $180^\circ$ about the second axis is $U_2(-\pi)$, which sends the amplitudes $(C_+,C_-)$ to $(C_-,-C_+)$.

## Expansion

The anticommutation relations $\sigma_j\sigma_k+\sigma_k\sigma_j=2\delta_{jk}I$ give $(n\cdot\sigma)^2=|n|^2I=I$, so the even and odd parts of the exponential series are $\cos(\theta/2)I$ and $-i\sin(\theta/2)\,n\cdot\sigma$. Since $n\cdot\sigma$ is Hermitian and traceless, $U_n(\theta)^*=\cos(\theta/2)I+i\sin(\theta/2)\,n\cdot\sigma=U_n(-\theta)$, and $\det U_n(\theta)=\cos^2(\theta/2)+\sin^2(\theta/2)=1$ because $n\cdot\sigma$ has eigenvalues $\pm1$. The group law holds because the exponents commute. For item 3, $U_n(\theta)=I$ forces $\sin(\theta/2)=0$ (as $n\cdot\sigma\neq0$) and $\cos(\theta/2)=1$. Item 4 is item 1 with the explicit Pauli matrices, for instance $-i\sigma_2=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. The Pauli matrices are those of the spin-1/2 matrices $J_k=(\hbar/2)\sigma_k$ linked above.

Statement prerequisites:

- [Spin-1/2 matrix Jx](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jx.md)
- [Spin-1/2 matrix Jy](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jy.md)
- [Spin-1/2 matrix Jz](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jz.md)

Proof prerequisites:

- [Spin-1/2 matrix Jx](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jx.md)
- [Spin-1/2 matrix Jy](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jy.md)
- [Spin-1/2 matrix Jz](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jz.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 6-1 to 6-5 and the summary of rotation matrices in Section 17-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_06.html#Ch6-S3)); the source derives the transformation amplitudes for rotations about the coordinate axes, including the sign change under a full turn.
