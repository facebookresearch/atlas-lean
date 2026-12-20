# Detecting resolvent commutation by unitary evolution

Let $A$ be a possibly unbounded self-adjoint operator on a separable complex Hilbert space $H$, and let $B:H\to H$ be bounded and linear. Write $R_A(z)=(A-zI)^{-1}$ for $z$ in the resolvent set $\rho(A)$. The following conditions are equivalent:

- For some $z\in\rho(A)$, $B$ commutes with both $R_A(z)$ and $R_A(\overline z)$.
- For every $t\in\mathbb R$, $Be^{-itA}=e^{-itA}B$.

All the operators in these commutation tests are bounded and defined on all of $H$; no self-adjointness assumption on $B$ is needed.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set and its bounded inverse operators.
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): self-adjointness concerns the operator together with its domain.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the test operator is bounded on the whole Hilbert space.
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): the group $U(t)$ is the bounded spectral exponential $e^{-itA}$ for each real time.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the coefficient formula and the star-homomorphism property give $\|(h(A)-g(A))x\|^2=\int |h-g|^2\,d\mu_x$ for bounded Borel functions, where $\mu_x(E)=\langle x,P_A(E)x\rangle$.
- [Fourier transform on the Schwartz space](../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the reverse direction tests the functional calculus on Fourier transforms of Schwartz functions. The convention here is $(2\pi)^{-1/2}\int f(t)e^{-it\lambda}\,dt$; this rescales the frequency and the value relative to the linked transform.
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): on Schwartz functions inversion identifies the range of this transform with the Schwartz class.
- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): on the spectrum, the resolvent coordinate $r(\lambda)=(\lambda-z)^{-1}$ separates points and never vanishes; extend it by zero at infinity and adjoin constants. Polynomials in $r,\bar r$ and constants uniformly approximate $C_0(\sigma(A))$. Thus commuting with the conjugate resolvent pair gives commutation with this continuous calculus. In the converse direction, Schwartz functions with constants adjoined separate points on the one-point compactification of $\mathbb R$; subtracting the value at infinity gives uniform density in $C_0(\mathbb R)$.
- [Difference bound for bounded spectral integrals](../../spectral-measures-and-integrals/integral/norm-spectral-integral-sub-le.md): uniform approximation on the spectrum implies operator-norm approximation of the corresponding operators, and commutation with bounded $B$ passes to that limit. In the converse apply this to the two kernels $(\lambda-i)^{-1}$ and $(\lambda+i)^{-1}$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): for a bounded Borel function $h$ and fixed $x$, approximate $h$ in $L^2(\mu_x+\mu_{Bx})$. The same compactly supported approximants $h_j$ give $h_j(A)x\to h(A)x$ and $h_j(A)Bx\to h(A)Bx$ in Hilbert-space norm, so $Bh(A)x=h(A)Bx$. Taking $h(\lambda)=e^{-it\lambda}$ gives the forward implication.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): test the time average against a vector. For a Schwartz weight $f$, $|f(t)e^{-it\lambda}|=|f(t)|$ is integrable against time times any finite positive scalar spectral measure. Fubini on the diagonal coefficient measures, followed by polarization, identifies $(2\pi)^{-1/2}\int f(t)U(t)x\,dt$ with $\widehat f(A)x$.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): $t\mapsto f(t)U(t)x$ is continuous and its norm is $|f(t)|\|x\|$. Bounded linear maps pass through this vector integral; thus commuting with every $U(t)$ implies commuting with $\widehat f(A)$. No operator-norm continuity of $U$ is assumed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=149), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, (4.22) and Lemma 4.5, p. 136; Lemma 4.9, (4.25) and proof, p. 137. See also §4.1, (4.10) and Lemmas 4.1–4.2, pp. 133–134, for integration in the functional calculus and commutation with bounded operators. For the spectral norm identity and approximation see §3.1, (3.17)–(3.21), p. 102, and §4.2, Lemmas 4.4–4.5, pp. 135–136. Pinned Mathlib supplies [passage of a continuous linear map through an integrable vector-valued function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L70-L71) and [integrability of a Schwartz function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L1137-L1140). These library results are proof inputs, not formalizations of the equivalence. The standing separability convention is in §1.2, p. 48.
