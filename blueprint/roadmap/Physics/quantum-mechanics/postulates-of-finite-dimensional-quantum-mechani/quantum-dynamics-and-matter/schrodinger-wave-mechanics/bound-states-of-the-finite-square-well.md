# Bound states of the finite square well

A particle in a one-dimensional square well of depth $V_0$ and width $2a$ has finitely many bound states, each nondegenerate, alternately even and odd in order of energy; their number is the least integer at least $2a\sqrt{2mV_0}/(\pi\hbar)$, so there is always at least one.

**Theorem.** Let $m,\hbar,a,V_0>0$ and $V(x)=-V_0$ for $|x|<a$, $V(x)=0$ for $|x|>a$. A *bound state of energy* $E\in\mathbb R$ is a nonzero $\psi:\mathbb R\to\mathbb C$ with $\psi\in L^2(\mathbb R)$, $\psi$ continuously differentiable on $\mathbb R$, twice differentiable on $\mathbb R\setminus\{-a,a\}$, and

$$
-\frac{\hbar^2}{2m}\psi''(x)+V(x)\psi(x)=E\,\psi(x)\qquad(x\ne\pm a).
$$

Put $z_0=a\sqrt{2mV_0}/\hbar$, and for $-V_0<E<0$ put $z=a\sqrt{2m(E+V_0)}/\hbar\in(0,z_0)$. Then:

1. Every bound-state energy lies in $(-V_0,0)$, and the bound states of a given energy, together with $0$, form a one-dimensional space spanned by a real function that is either even or odd.
2. $E$ is the energy of an even bound state if and only if $\cos z\ne0$ and $z\tan z=\sqrt{z_0^2-z^2}$, and of an odd bound state if and only if $\sin z\ne0$ and $-z\cot z=\sqrt{z_0^2-z^2}$.
3. The number of bound-state energies is $N=\lceil2z_0/\pi\rceil\ge1$. Listed as $E_1<\cdots<E_N$, the $j$-th has $z_j\in\big((j-1)\tfrac\pi2,\,j\tfrac\pi2\big)$ and an even bound state for odd $j$, an odd one for even $j$.

In particular a well of any depth and width has a bound ground state, which is even, and a second bound state exists exactly when $z_0>\pi/2$. As $z_0$ grows, $z_j\to j\pi/2$ and the levels $E_j+V_0=\hbar^2z_j^2/(2ma^2)$ approach those of the infinite well of width $2a$. Feynman discusses qualitatively why only discrete energies give solutions that stay bounded far from a potential well. The matching conditions of item 2, the interval containing each level, the existence of an even ground state and the threshold $z_0>\pi/2$ for the first odd state follow Tong's treatment; the count in item 3 combines those intervals.

## Depends on

None.

## Proof depends on

None.

## Expansion

Outside the well, with $\kappa=\sqrt{-2mE}/\hbar$, the square-integrable solutions are $Ce^{-\kappa|x|}$ on each side when $E<0$, and none exist for $E\ge0$, where the solutions are bounded oscillations or affine functions; for $E\le-V_0$ the solution inside is a combination of real exponentials or an affine function, and matching value and derivative at $\pm a$ with decaying exponentials outside is impossible. Inside, $\psi=\alpha\cos(kx)+\beta\sin(kx)$ with $k=z/a$. Since $V$ is even, $\psi(-x)$ is again a bound state, and uniqueness of the decaying solution outside, up to a factor, makes the space one-dimensional, hence spanned by an even or an odd function. Matching $\psi'/\psi$ at $x=a$ gives $k\tan(ka)=\kappa$ for even and $-k\cot(ka)=\kappa$ for odd states, that is item 2 with $(ka)^2+(\kappa a)^2=z_0^2$. On each interval $(n\pi,n\pi+\tfrac\pi2)$ the function $z\tan z$ increases from $0$ to $+\infty$, on each interval $(n\pi+\tfrac\pi2,(n+1)\pi)$ the function $-z\cot z$ does, both are negative on the other quarter periods, and $\sqrt{z_0^2-z^2}$ decreases from its value at the left end to $0$ at $z_0$; so each interval whose left end is below $z_0$ contains exactly one solution and the others none. There are $\lceil2z_0/\pi\rceil$ such intervals.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 16-5 and 16-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S6)); the source introduces the Schrödinger equation on the line and explains how the condition that the wave function stay finite selects discrete energies in a potential well.
- D. Tong, *Lectures on Quantum Mechanics*, University of Cambridge lecture notes, Section 2.3.1, Eqs. (2.32)–(2.38) in the version read in November 2026 ([author's page](https://davidtong.org/teaching/quantum-mechanics/)); the notes derive the even and odd matching conditions, locate the levels in successive intervals of $ka$, show that an even ground state always exists and give the condition for the first odd state.
