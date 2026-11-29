# Precession of a spin one-half in a uniform magnetic field

Under the Hamiltonian $-\mu\,\sigma\cdot B$ of a spin one-half in a constant magnetic field, the vector of expectation values of the Pauli matrices rotates rigidly about the field direction at the angular frequency $2\mu|B|/\hbar$, the quantum form of Larmor precession.

**Theorem.** Let $\hbar>0$, $\mu\in\mathbb R$, $B>0$ and $n\in\mathbb R^3$ with $|n|=1$, and let $H=-\mu B\,n\cdot\sigma$. For a unit vector $\psi_0\in\mathbb C^2$ let $\psi(t)=e^{-iHt/\hbar}\psi_0$ and $s(t)=(\langle\psi(t),\sigma_k\psi(t)\rangle)_{k=1,2,3}\in\mathbb R^3$. With $\omega=2\mu B/\hbar$, for every $t\in\mathbb R$

$$
s(t)=\cos(\omega t)\,s(0)-\sin(\omega t)\,n\times s(0)+\big(1-\cos(\omega t)\big)\,(n\cdot s(0))\,n ,
$$

that is, $s(t)$ is $s(0)$ rotated by the angle $-\omega t$ about $n$ in the right-handed sense. Equivalently $\dot s(t)=\omega\,s(t)\times n$. Moreover $|s(t)|=1$ and $n\cdot s(t)=n\cdot s(0)$ for all $t$.

Writing $S=\frac\hbar2\sigma$ and $\mu\sigma=\gamma S$ with $\gamma=2\mu/\hbar$, the equation $\dot s=\omega\,s\times n$ is the classical equation $\dot S=\gamma S\times B$ for the precession of a magnetic moment, here satisfied exactly by the expectation values. For an electron $\mu$ is negative and the precession runs the other way.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Spin-1/2 matrix Jx](../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jx.md)
- [Spin-1/2 matrix Jy](../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jy.md)
- [Spin-1/2 matrix Jz](../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jz.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Spin-one-half rotation operators](spin-half-rotation-operator.md)

## Expansion

The propagator is $e^{-iHt/\hbar}=U_n(-\omega t)$ in the notation of the spin-one-half rotation operators. The key identity is

$$
U_n(\theta)\,(a\cdot\sigma)\,U_n(\theta)^*=(R_n(\theta)a)\cdot\sigma\qquad(a\in\mathbb R^3),
$$

where $R_n(\theta)a=\cos\theta\,a+\sin\theta\,n\times a+(1-\cos\theta)(n\cdot a)n$; it follows from the closed form $U_n(\theta)=\cos(\theta/2)I-i\sin(\theta/2)\,n\cdot\sigma$ and the product rule $(a\cdot\sigma)(b\cdot\sigma)=(a\cdot b)I+i(a\times b)\cdot\sigma$. Then $s_k(t)=\langle\psi_0,U_n(\theta)^*\sigma_kU_n(\theta)\psi_0\rangle$ with $\theta=-\omega t$, and $U_n(\theta)^*\sigma_kU_n(\theta)=(R_n(-\theta)e_k)\cdot\sigma$ gives $s_k(t)=(R_n(-\theta)e_k)\cdot s(0)=(R_n(\theta)s(0))_k$, since $R_n(-\theta)$ is the transpose of $R_n(\theta)$. The identity $|s|=1$ for a unit vector of $\mathbb C^2$ follows from $\sum_k|\langle\psi,\sigma_k\psi\rangle|^2=\|\psi\|^4$. The conjugation identity also gives the two-to-one map of $SU(2)$ onto the rotation group.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 7-5, Sections 10-6 and 10-7, and Section 11-2 ([official online edition](https://www.feynmanlectures.caltech.edu/III_07.html#Ch7-S5)); the source writes the Hamiltonian of a spin one-half in a magnetic field with the Pauli matrices and shows that the spin direction precesses at the frequency $2\mu B/\hbar$.
