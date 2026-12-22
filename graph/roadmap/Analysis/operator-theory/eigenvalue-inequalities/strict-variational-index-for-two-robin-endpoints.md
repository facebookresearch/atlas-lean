# Strict variational index for two Robin endpoints

On $(0,L)$, $L>0$, consider $-X''=\lambda X$ with $X'(0)=\alpha X(0)$ and $X'(L)=-\beta X(L)$ for real $\alpha,\beta$. Write $N_{\alpha,\beta}(t)$ for the number of eigenvalues strictly below a real threshold $t$, counted with multiplicity. Define on the real space $H^1(0,L)$

$$Q_{\alpha,\beta}(u)=\int_0^L |u'|^2\,dx+\alpha |u(0)|^2+\beta |u(L)|^2,\qquad P(u)=\int_0^L |u|^2\,dx.$$

For every positive integer $m$, $N_{\alpha,\beta}(t)\ge m$ if and only if there exists an $m$-dimensional subspace on which $Q_{\alpha,\beta}(u)-tP(u)<0$ for every nonzero $u$. No endpoint condition is imposed on the trial functions. Increasing either endpoint parameter while keeping the other fixed cannot increase $N_{\alpha,\beta}(t)$; equivalently, each ordered eigenvalue is nondecreasing in each parameter.

## Depends on

- [Robin eigenfunctions on a centered interval](../spectral-theory/spectrum-of-self-adjoint-operators/negative-modes-for-equal-robin-parameters/robin-eigenfunctions-on-a-centered-interval.md): the problem on $(0,L)$ is that problem translated by $L/2$ (the substitution $x\mapsto x-L/2$), with half-length $L/2$ in place of its $L$ and the same parameters $\alpha,\beta$.
- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): the trial functions are square integrable with square-integrable weak derivative, on a common form domain for all endpoint penalties.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the two endpoint penalties use the boundary traces of the trial function.

## Proof depends on

- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): on the interval the two Robin signs give a positive coefficient sign for each endpoint term in the integration-by-parts expression for the energy: the outward derivative is minus the coordinate derivative on the left.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): in a spectral representation of the form, projecting onto energies strictly below the threshold separates negative directions from those with nonnegative shifted energy. Threshold eigenfunctions themselves have zero shifted energy.

## Expansion

Attach the trial-space count for a self-adjoint operator bounded below (a subspace of the form domain of dimension $k$ on which the form is below $\lambda$ times the squared norm gives $\dim\operatorname{Ran}P_A((-\infty,\lambda))\ge k$; Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., Theorem 4.15(i), p. 141), the purely discrete spectrum and orthonormal eigenbasis of the regular interval Robin realization (Teschl, Theorem 9.10, p. 228), and the identification of its quadratic form with (4.A.24) on $H^1(0,L)$, which Ivrii accepts without proof as the special case of the general variational description, p. 167.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=177), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.A, Theorems 4.A.1–4.A.2, (4.A.24)–(4.A.26), p. 167. The text accepts the variational characterization without proof and uses it to compare the two endpoint parameters; the Robin conditions are (4.2.27)–(4.2.28), p. 135.
- Proof inputs only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), AMS Graduate Studies in Mathematics 157 (2014), §4.5, Theorem 4.15(i), (4.44)–(4.45), p. 141, for the lower bound on spectral projection rank; [§9.2, Theorem 9.10](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=240), (9.33), p. 228, for discreteness and the orthonormal eigenbasis in the separated regular interval problem.
