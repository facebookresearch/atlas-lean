# Rapid escape from a ball at the minimal speed

Let $H_0=-\Delta$ on $L^2(\mathbb R^n)$ and let $f\in C_c^\infty(\mathbb R)$ have support in $(a^2,b^2)$ with $0<a<b$. For $R\in\mathbb R$ put $E_+=P_D((R,\infty))$ and $E_-=P_D((-\infty,-R))$. Write $X_t$ for multiplication by the indicator of $\{|x|<2a|t|\}$. For each positive integer $N$ there is a constant $C$ such that

$$\|X_t e^{-itH_0} f(H_0) E_+\|\le C(1+|t|)^{-N}\quad(t\ge0),$$

$$\|X_t e^{-itH_0} f(H_0) E_-\|\le C(1+|t|)^{-N}\quad(t\le0).$$

Both norms are operator norms; the dilation projection acts first on the input.

## Depends on

- [Incoming and outgoing dilation subspaces](incoming-and-outgoing-dilation-subspaces.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on


- [Mellin diagonalization of the dilation generator](mellin-diagonalization-of-the-dilation-generator.md)
- [Non-stationary phase estimate](../../../../distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md): apply integration by parts where the radial phase gradient cannot vanish; uniform control of the normalized phase is needed for a uniform operator estimate.
- [Fourier reflection of the dilation spectrum](fourier-reflection-of-dilations.md)
- [Uniform radial phase-derivative bound for Perry’s estimate](uniform-radial-phase-derivative.md)
- [Mellin half-line norm of the energy-localized free kernel](mellin-half-line-kernel-norm.md)

## Expansion

Justify the uniform nonstationary-phase step invoked after (12.28) in §12.2, p. 288: control the higher radial derivatives of the phase after division by $1+t+|\lambda|$, and handle bounded $t$ without losing decay as $\lambda\to-\infty$. Problem 12.1 on p. 288 poses the scalar integration-by-parts argument as an exercise. Square the uniform pointwise bound and integrate it over the Mellin half-line and sphere using the projected-norm identity. Then integrate over the spatial ball $|x|<2at$, accounting for its volume growth, to obtain the operator-norm decay. The sign of the angular term can be reversed by $\omega\mapsto-\omega$ in the spherical integral.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=299), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.2, Lemma 12.5 (Perry’s estimate), (12.27) and proof (12.28), pp. 287–288; (12.20), p. 286, for reflection of the dilation parameter under spatial Fourier transform.
