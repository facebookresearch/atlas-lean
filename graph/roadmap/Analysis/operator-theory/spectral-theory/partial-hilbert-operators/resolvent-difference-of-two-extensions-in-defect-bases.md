# The resolvent difference of two self-adjoint extensions in defect-space coordinates

Let $A$ be a densely defined symmetric operator on a separable complex Hilbert space $H$, with the inner product linear in its second argument. Let $A_1,A_2$ be self-adjoint extensions of $A$: each $D(A_\ell)$ contains $D(A)$ and the two actions agree there. At a common resolvent point $z$ put $R_\ell(z)=(A_\ell-zI)^{-1}$, the bounded inverse defined on all of $H$. In particular one may take any nonreal $z$.

For $w=z,\bar z$, let $(e_j(w))$ be an orthonormal basis of $N_w=\ker(A^*-wI)$. Define the coefficients $a^{(\ell)}_{kj}(z)=\langle e_k(z),R_\ell(z)e_j(\bar z)\rangle$. For every $x\in H$,

$$ (R_1(z)-R_2(z))x=\sum_j\langle e_j(\bar z),x\rangle\sum_k\bigl(a^{(1)}_{kj}(z)-a^{(2)}_{kj}(z)\bigr)e_k(z). $$

These are successive Hilbert-space expansions on vectors. The input coefficients use the defect space at $\bar z$ and the answer lies in the one at $z$; the two must not be interchanged.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Symmetric operator](../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of domains.
- [The adjoint of a partial linear map](adjoint-of-a-partial-linear-map.md): the defect space consists of those $v\in D(A^*)$ with $A^*v=wv$.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): both resolvents, and hence their difference, are bounded on the original Hilbert space.

## Proof depends on

- [Kernel of the adjoint of a densely defined operator](../../symmetric-and-closed-unbounded-operators/kernel-of-the-adjoint.md)
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/of-complete-space.md): write $D(z)=R_1(z)-R_2(z)$. Both inverses send $(A-zI)y$ to $y$ for $y\in D(A)$, so their difference vanishes on the shifted range and by continuity on its closure. Orthogonal decomposition leaves only the projection of the input onto $\operatorname{Ran}(A-zI)^\perp=N_{\bar z}$. The same argument at $\bar z$, together with $D(z)^*=D(\bar z)$, puts the output in $N_z$.
- [A separable Hilbert space admits a countable Hilbert basis](../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md): expand the projected input in the basis of $N_{\bar z}$ and apply the bounded difference to that norm limit. Each image $D(z)e_j(\bar z)$ has its own expansion in $N_z$, whose coefficients are the differences of the displayed matrix entries.
- [The adjoint of the resolvent of a self-adjoint operator](adjoint-of-a-self-adjoint-resolvent.md): applying the formula to both extensions gives $D(z)^*=D(\bar z)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=106), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.6, Lemma 2.30, (2.115)–(2.116) and proof, p. 94. For the resolvent convention see §2.4, pp. 83–85.
- Pinned Physlib: [nonreal points belong to the resolvent set of a self-adjoint operator](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/SelfAdjoint.lean#L70 "LinearPMap.IsSelfAdjoint.mem_resolventSet_of_im_ne_zero"); [bounded inverse equations for a resolvent](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded/EssentialSpectrum/Weyl.lean#L61-L68 "QuantumMechanics.Essential.IsResolventAt"). Pinned Mathlib: [norm expansion in a Hilbert basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445-L446 "HilbertBasis.hasSum_repr").
