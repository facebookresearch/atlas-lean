# Equipartition for a quadratic degree of freedom

In the classical canonical ensemble at temperature $T>0$, a coordinate entering the energy only through a term $aq^2$ with $a>0$ carries mean energy $\langle aq^2\rangle = k_BT/2$, whatever the rest of the energy function.

Let $H(q,z) = aq^2+K(z)$ on $\mathbb R\times\mathbb R^d$ with $a>0$ and $K$ measurable with $0<\int e^{-\beta K(z)}dz<\infty$, where $\beta = 1/(k_BT)$. Under the canonical density $e^{-\beta H}/Z$, $q$ is independent of $z$, Gaussian with mean $0$ and variance $1/(2a\beta)$, and

$$\langle aq^2\rangle = \frac{1}{2\beta} = \frac{k_BT}{2}.$$

More generally, if $H(\mathbf q,z) = \mathbf q^{\mathsf T}A\mathbf q+K(z)$ with $A$ symmetric positive definite of size $n$, then $\langle\mathbf q^{\mathsf T}A\mathbf q\rangle = nk_BT/2$. Examples: the translational kinetic energy of a molecule averages $\tfrac32k_BT$; a one-dimensional classical harmonic oscillator averages $k_BT$.

## Expansion

The density factorises, and $\int aq^2e^{-\beta aq^2}dq\big/\int e^{-\beta aq^2}dq = 1/(2\beta)$ by differentiating $\log\int e^{-\beta aq^2}dq = \tfrac12\log(\pi/(\beta a))$ in $\beta$. The matrix case reduces to this by diagonalising $A$. Quantised oscillators violate equipartition: the mean energy above the ground state, $\hbar\omega/(e^{\hbar\omega/k_BT}-1)$, is below $k_BT$ and tends to $0$ as $T\to0$; with the zero-point energy kept, the mean energy $(\hbar\omega/2)\coth(\hbar\omega/2k_BT)$ tends to $\hbar\omega/2$ instead (Physics 127a notes, Eq. (14)). This is the origin of frozen degrees of freedom.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 39-4: [Chapter 39](https://www.feynmanlectures.caltech.edu/I_39.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 40-6: [Chapter 40](https://www.feynmanlectures.caltech.edu/I_40.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 41-1: [Chapter 41](https://www.feynmanlectures.caltech.edu/I_41.html).
- R. Fitzpatrick, *Thermodynamics and Statistical Mechanics*, lecture notes, University of Texas at Austin, Ch. 7, "Equipartition Theorem", Eqs. (7.124)–(7.135) (the general theorem for an energy that splits into a term $bp_i^2$ and a remainder independent of $p_i$): [section](https://farside.ph.utexas.edu/teaching/sm1/Thermalhtml/node82.html).
- Physics 127a: Class Notes, Lecture 7, "Canonical Ensemble – Simple Examples", California Institute of Technology, Eqs. (2)–(7) (the classical oscillator and the equipartition statement) and (10)–(14) (the quantum oscillator): [Lecture 7](http://crossgroup.caltech.edu/Ph127/a/Lecture_7.pdf).
- R. C. Tolman, *The Principles of Statistical Mechanics*, Oxford University Press, 1938, §35, "The general principle of equipartition", Eqs. (35.5)–(35.6), pp. 95–97 (the general principle $\langle q_i\,\partial\varepsilon/\partial q_i\rangle = kT$ for each variable on whose range limits the energy grows without bound, which covers energies with cross terms).
