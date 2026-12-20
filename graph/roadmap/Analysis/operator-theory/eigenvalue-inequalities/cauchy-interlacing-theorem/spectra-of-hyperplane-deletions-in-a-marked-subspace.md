# Spectra of hyperplane deletions in a marked subspace

Let $E$ be a labeled $k$-dimensional complex Hilbert space and $d\ge k\ge2$ known. A model is a Hermitian operator $A$ on a $d$-dimensional Hilbert space with an isometry $V$ from $E$ into it. For each unit $x\in E$ observe only the eigenvalues, counted with multiplicity, of $A$ compressed to $(Vx)^\perp$. Write $q_x(z)$ for their monic polynomial of degree $d-1$. The spectrum of $A$ itself is **not** supplied. Two models are equivalent if a unitary intertwines their operators and matches their isometries on each labeled vector in $E$.

There is a finite list of all compatible equivalence classes. For realizable data it is determined by just $k^2$ deletion spectra; for arbitrary proposed data these probes give the candidate list and any extra readings must agree with it as described below. Fix an orthonormal basis $e_i$ of $E$, use its $k$ vectors, and for every $i<j$ use $(e_i+e_j)/\sqrt2$ and $(e_i+i e_j)/\sqrt2$. No claim of minimal probe count is made. If the hidden dimension $h=d-k$ satisfies $h<k-1$, any realizable data have a **unique** class. This threshold is sharp in every input dimension: for every $h\ge k-1$ even the spectra for *all* directions can agree for models with different parent spectra.

**Finite range test.** Require each measured spectrum to be a multiset of $d-1$ real numbers. Recover the Hermitian-coefficient matrix polynomial $B(z)$ on $E$ for which $q_x(z)=x^*B(z)x$ on the designated probes; here $x^*B(z)x=\langle x,B(z)x\rangle$, with the inner product linear in the second slot. Its leading coefficient is $I_E$; check the same identity on all additional readings, if supplied. Set $D(z)=\det B(z)$. Enumerate all monic real-rooted degree-$d$ polynomials $p(z)$ such that $p^{k-1}$ divides $D$. For each candidate form $B/p$ entrywise and retain it precisely when

$$\frac{B(z)}{p(z)}=\sum_{\lambda:p(\lambda)=0}\frac{W_\lambda}{z-\lambda},\qquad W_\lambda\succeq0,\qquad \sum_\lambda W_\lambda=I_E,\qquad \operatorname{rank}W_\lambda\le\operatorname{ord}_\lambda p.$$

Use distinct roots in this sum. A pole of order greater than one is forbidden; a zero residue at a parent eigenvalue is allowed. The equality is an exact rational-function check after cancellation, so it includes degenerate data. Each retained $p$ is the characteristic polynomial of exactly one equivalence class of marked models; the converse also holds. Thus an empty list rejects the data. In the low-hidden-dimension regime, at every root $\lambda$ of $D$ the only possible parent multiplicity is $\lfloor\operatorname{ord}_\lambda D/(k-1)\rfloor$. This shortcut identifies the candidate but does not waive the range test.

## Depends on

- [Compression of an operator to a subspace](compression.md): deleting a direction means restricting to its orthogonal complement **and projecting back** to that complement. The measured polynomial is the characteristic polynomial of this compression, not that of a rank-one perturbation of the parent. Replacing $V$ by the inclusion after a unitary coordinate change does not alter any labeled reading.

## Proof depends on

- [Rayleigh form of a compression](compression-rayleigh.md): each deletion polynomial is a compressed quadratic form of the adjugate of $zI-A$.
- [Scalar spectral measure of a vector](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the eigenprojections of $A$ give the residues $W_\lambda$.

## Expansion

A good expansion links:

- the cofactor identity $q_x(z)=\langle Vx,\operatorname{adj}(zI-A)\,Vx\rangle$ for a unit vector $x$;
- the polarization identity for a sesquilinear form (Teschl, Problem 0.22, (0.55), printed p. 25) and the recovery of a Hermitian-coefficient matrix polynomial from $x^*B(z)x$ at the $k^2$ probes;
- the Schur-complement identity $\det V^*\operatorname{adj}(zI-A)V=p^{k-1}q$, where $p=\det(zI-A)$ and $q$ is the characteristic polynomial of the compression of $A$ to $(VE)^\perp$;
- the realization and uniqueness of a marked model from a residue family $W_\lambda\succeq0$ with $\sum_\lambda W_\lambda=I_E$ and $\operatorname{rank}W_\lambda\le\operatorname{ord}_\lambda p$;
- the two-by-two block example with fixed eigenvalues showing that the threshold $h<k-1$ is sharp.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=79), AMS Graduate Studies in Mathematics 157 (2014), §2.2, (2.16)–(2.17), printed p. 67, for quadratic forms and polarization; §3.1, finite-dimensional example (3.24)–(3.25), printed p. 103, for the eigenprojection calculus and scalar spectral weights. The main result is derived here.
