# Ehrenfest relations for a particle on the line

For a Schwartz-class solution of the one-dimensional Schrödinger equation with a smooth potential whose derivatives grow at most polynomially, the norm is conserved, the mean position moves with the mean momentum over the mass, and the mean momentum changes at the mean force $-V'$.

**Theorem.** Let $m,\hbar>0$ and let $V:\mathbb R\to\mathbb R$ be smooth with every derivative bounded by a polynomial. Let $\psi:\mathbb R\to\mathcal S(\mathbb R)$ be differentiable as a map into the Fréchet space $\mathcal S(\mathbb R)$ of Schwartz functions, with

$$
i\hbar\,\partial_t\psi(t)=-\frac{\hbar^2}{2m}\,\psi(t)''+V\,\psi(t)\qquad(t\in\mathbb R).
$$

Define

$$
N(t)=\int|\psi|^2\,dx,\qquad X(t)=\int x\,|\psi|^2\,dx,\qquad P(t)=\int\overline{\psi}\,(-i\hbar\,\psi')\,dx .
$$

Then $N$, $X$ and $P$ are real and differentiable, and

$$
N'(t)=0,\qquad X'(t)=\frac{P(t)}m,\qquad P'(t)=-\int V'(x)\,|\psi(t,x)|^2\,dx .
$$

These are the expectation values of the [position operator](../../postulates-of-finite-dimensional-quantum-mechani/position-operator.md) and of $\hbar$ times the [momentum operator](../../postulates-of-finite-dimensional-quantum-mechani/momentum-operator.md), which is written there with $\hbar=1$. For a normalized state the relations say $\frac{d}{dt}\langle x\rangle=\langle p\rangle/m$ and $\frac{d}{dt}\langle p\rangle=\langle-V'\rangle$, the quantum counterpart of Newton's law; they give Newton's law for the means only when $\langle V'(x)\rangle=V'(\langle x\rangle)$, as for a potential of degree at most two. Both are instances of $\frac d{dt}\langle Q\rangle=\frac i\hbar\langle[H,Q]\rangle$, Feynman's rule for the change of averages with time. The theorem assumes a solution of this regularity; for the harmonic oscillator, for example, Schwartz initial data give one.

## Depends on

- [Position operator](../../postulates-of-finite-dimensional-quantum-mechani/position-operator.md)
- [Momentum operator](../../postulates-of-finite-dimensional-quantum-mechani/momentum-operator.md)

## Proof depends on

- [Position operator](../../postulates-of-finite-dimensional-quantum-mechani/position-operator.md)
- [Momentum operator](../../postulates-of-finite-dimensional-quantum-mechani/momentum-operator.md)

## Expansion

Multiplication by $V$, by $V'$ and by $x$, and differentiation, are continuous linear maps of $\mathcal S(\mathbb R)$ into itself, and the integrals above are continuous sesquilinear pairings on it, so $N,X,P$ are differentiable with the product rule. Write $H\psi=-\frac{\hbar^2}{2m}\psi''+V\psi$, which is symmetric on $\mathcal S$ by integration by parts. Then $N'=\frac2\hbar\operatorname{Im}\langle\psi,H\psi\rangle=0$. With $(Q\psi)(x)=x\psi(x)$ and $p=-i\hbar\,d/dx$, the derivative of $\langle\psi,Q\psi\rangle$ is $\frac i\hbar\langle\psi,[H,Q]\psi\rangle$ and $[H,Q]\psi=-\frac{\hbar^2}m\psi'$, so $X'=-\frac{i\hbar}m\langle\psi,\psi'\rangle=P/m$; likewise $[H,p]\psi=i\hbar V'\psi$ gives $P'$. The reality of $P$ is the symmetry of $p$ on $\mathcal S$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 20-7, with Section 7-4 ([official online edition](https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7)); the source derives the time derivative of an average from the commutator with the Hamiltonian and obtains the classical equations for the averages of position and momentum.
