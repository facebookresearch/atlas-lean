# Stable Hill potentials from the next-zero map

Fix a known period $L>0$. Call a real coefficient $q$ *stable* if it is smooth and $L$-periodic and the monodromy of $y''+q(t)y=0$ over one period is conjugate over the reals to a rotation (including $I$ and $-I$). No pointwise sign condition on $q$ is required. For every real $x$ start a shot at $y(x)=0$, $y'(x)=1$ and let $F(x)$ be its **first** later zero, in the fixed real coordinate; the entire lift $F$, not just its reduction modulo $L$, is the datum. A stable coefficient is *realizing* for a function $F$ if its first-zero map is $F$.

Range test: a function $F:\mathbb R\to\mathbb R$ has a realizing stable coefficient if and only if $F$ is a smooth increasing diffeomorphism of the line with $F(x+L)=F(x)+L$ and $F(x)>x$, and, writing $F^0(x)=x$ and $F^j$ for iterates,

$$v_m(x)=\frac1m\sum_{j=0}^{m-1}(F^j)'(x)\longrightarrow v(x)$$

on one period in $C^\infty$ (uniform convergence at every derivative order), with $v$ strictly positive. In that case set

$$ B=\int_0^{F(0)}v(t)dt,\qquad \theta(x)=\frac{\pi}{B}\int_0^x v(t)dt,\qquad \alpha=\theta(L)>0.$$

Then $\theta(F(x))=\theta(x)+\pi$, $\theta(x+L)=\theta(x)+\alpha$, and

$$ Q(\theta)=\theta'^2+\frac12\left(\frac{\theta'''}{\theta'}-\frac32\left(\frac{\theta''}{\theta'}\right)^2\right)$$

is a realizing stable coefficient.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the monodromy of the system on $(y,y')$ over one period, which defines the stable class.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): global smooth solutions and uniqueness for initial data, used for the shots and the fundamental matrices.
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): the constant Wronskian of two solutions, normalized to one, which gives the phase $\psi$ with $\psi'>0$.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): a smooth periodic function is the sum of its absolutely convergent Fourier series, used for the averages along an irrational rotation.

## Expansion

A good expansion links:

- Averages $\frac1m\sum_{j<m}b(s+j\pi)$ of a smooth positive $a$-periodic function $b$ converge in $C^\infty$ to a positive smooth function, for rational and irrational $\pi/a$.
- The phase form of a stable Hill equation: solutions $\psi'^{-1/2}(\cos\psi,\sin\psi)$ with Wronskian one, and the coefficient $Q(\psi)$ recovered from a phase.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1), printed p. 217, (9.5)–(9.6) and Theorem 9.1, (9.8)–(9.9), printed pp. 218–219, for the Sturm–Liouville equation, Wronskian and initial-value facts. Here the Schrödinger potential at zero energy is $-q$ with both leading coefficient and weight one.

The main result is derived here.
