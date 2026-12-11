# Detecting resolvent commutation by unitary evolution

Let $A$ be a possibly unbounded self-adjoint operator on a separable complex Hilbert space $H$, and let $B:H\to H$ be bounded and linear. Write $R_A(z)=(A-zI)^{-1}$ for $z$ in the resolvent set $\rho(A)$. The following conditions are equivalent:

- For some $z\in\rho(A)$, $B$ commutes with both $R_A(z)$ and $R_A(\overline z)$.
- For every $t\in\mathbb R$, $Be^{-itA}=e^{-itA}B$.

All the operators in these commutation tests are bounded and defined on all of $H$; no self-adjointness assumption on $B$ is needed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness concerns the operator together with its domain.
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/bounded-linear-operator.md): the test operator is bounded on the whole Hilbert space.
- [The unitary exponential of a self-adjoint operator](../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): the group $U(t)$ is the bounded spectral exponential $e^{-itA}$ for each real time.

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-integration-against-a-pvm.md): in the forward direction apply commutation for the bounded Borel calculus to the functions $\lambda\mapsto e^{-it\lambda}$.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the reverse direction tests the functional calculus on Fourier transforms of Schwartz functions. The convention here is $(2\pi)^{-1/2}\int f(t)e^{-it\lambda}\,dt$; this rescales the frequency and the value relative to the linked transform.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): on Schwartz functions inversion identifies the range of this transform with the Schwartz class.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): with constants adjoined on the one-point compactification, Schwartz functions form a point-separating star algebra. Uniform approximation and subtraction of the value at infinity give density in $C_0(\mathbb R)$; this includes the two nonreal resolvent kernels needed for the test.

## Expansion

Attach bounded-Borel preservation of resolvent commutation (Lemma 4.5, p. 136) and the vectorwise spectral-integral interchange and bounded-operator passage through the integral (Lemma 4.1, (4.16), and Lemma 4.2, pp. 133–134), as used on the Fourier averages in Lemma 4.9. The differentiability of the unitary group on the generator domain alone is not the printed proof.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=149), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, (4.22) and Lemma 4.5, p. 136; Lemma 4.9, (4.25) and proof, p. 137. See also §4.1, (4.10) and Lemmas 4.1–4.2, pp. 133–134, for integration in the functional calculus and commutation with bounded operators.
