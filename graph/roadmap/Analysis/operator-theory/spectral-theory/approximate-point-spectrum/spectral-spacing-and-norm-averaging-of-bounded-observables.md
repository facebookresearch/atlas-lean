# Spectral spacing and norm averaging of bounded observables

Let $A$ be self-adjoint, possibly unbounded, on a nonzero complex Hilbert space $H$. Let $E_A$ be the projection-valued spectral measure of $A$. Put $U_t=e^{-itA}$ (defined by the spectral calculus of $A$) and $\alpha_t(X)=U_t^*XU_t$, and let $\mathcal C$ be the bounded operators commuting with every $U_t$. For $X\in B(H)$ define the weak operator integral

$$M_T(X)=\frac1T\int_0^T\alpha_t(X)\,dt,\qquad T>0.$$

The following are equivalent:

1. For some $\gamma>0$, any two **distinct** points of $\sigma(A)$ have distance at least $\gamma$.
2. For every bounded $X$, $M_T(X)$ has an operator-norm limit as $T\to\infty$.
3. The maps $M_T$ converge uniformly in operator norm on the unit ball of $B(H)$.

Under the spacing condition the limit is the projection onto the commutant given by retaining the whole diagonal spectral blocks:

$$D(X)=\sum_{\lambda\in\sigma(A)}P_\lambda X P_\lambda,\qquad P_\lambda=E_A(\{\lambda\}).$$

The sum here converges in the **strong operator topology**, even though the time averages converge in norm. Multiplicity inside a block is unrestricted. There is a nonnegative time density of mass one and first absolute moment at most $\pi/\gamma$ whose weighted conjugation average equals $D$ exactly. In particular

$$\|M_T(X)-D(X)\|\le \frac{2\pi}{\gamma T}\|X\|,\qquad
 \|X-D(X)\|\le \frac{\pi}{\gamma}\|[A,X]\|.$$

The second estimate assumes $XD(A)\subset D(A)$ and that $AX-XA$ on $D(A)$ extends to a bounded operator. The inverse-time order in the first estimate cannot in general be improved, even for two spectral values; the displayed constants are not claimed optimal. If the spectrum is a singleton, separation is vacuous and $D(X)=X$.

Without uniform separation there are rank-one operators of norm one, each at norm distance one from $\mathcal C$, with bounded commutators tending to zero in norm. There is also **one fixed bounded self-adjoint** $X$ of norm one satisfying $\operatorname{dist}(M_T(X),\mathcal C)=1$ for every $T>0$. Thus failure is not just a lack of a common rate for separately convergent observables.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- a page stating that the spectral measure of a self-adjoint operator is supported on its spectrum, and that every open interval meeting the spectrum has a nonzero spectral projection;
- a page stating that a bounded operator commuting with every $e^{-itA}$ commutes with every spectral projection of $A$ (Teschl, §4.2, Lemmas 4.5 and 4.9, printed pp. 136–137);
- a page stating that bounded weak operator integrals $\int k(t)\,U_t^*XU_t\,dt$, $k\in L^1(\mathbb R)$, exist and have norm at most $\|k\|_1\|X\|$;
- a page stating the translation rule for the Fourier transform (Teschl, §7.1, (7.5), posed as an exercise, printed p. 188);
- a page stating the Stone–Weierstrass theorem for $C_0$ of a locally compact space;
- a page stating that a nonnegative density of mass one and first absolute moment at most $\pi/\gamma$ averages the conjugations to $D$ when distinct spectral points are at least $\gamma$ apart;
- a page stating the bound $\|U_h^*XU_h-X\|\le|h|\,\|[A,X]\|$ under the commutator hypotheses above.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=165), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21), printed p. 153, for conjugation of an observable. The main result is derived here.
