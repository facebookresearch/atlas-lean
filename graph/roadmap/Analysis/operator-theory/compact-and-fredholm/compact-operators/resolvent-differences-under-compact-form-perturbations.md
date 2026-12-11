# Resolvent differences under compact form perturbations

Let $A\ge\gamma I$ be self-adjoint on a separable complex Hilbert space, with quadratic form $q_A$ and form domain $Q=D((A-\gamma I)^{1/2})$. Let $q$ be a Hermitian form defined on $Q$ or on a larger domain. Suppose $q$ is **relatively form compact**: for some $\lambda_0>-\gamma$, the form on the Hilbert space given by $x\mapsto q[(A+\lambda_0 I)^{-1/2}x]$ is represented by a compact operator. Here brackets denote the diagonal value of a form.

Then $q$ has relative form bound zero: for each $\varepsilon>0$ there is a finite $b_\varepsilon\ge0$ such that

$$|q[u]|\le\varepsilon\|(A-\gamma I)^{1/2}u\|^2+b_\varepsilon\|u\|^2\qquad (u\in Q).$$

More generally, let $q_1$ be a Hermitian form on $Q$ with relative form bound strictly less than one with respect to $q_A$. Let $S_1$ and $S_2$ be the self-adjoint operators of the form sums $q_A+q_1$ and $q_A+q_1+q$, respectively, both on $Q$. Their resolvents differ by a compact operator at each common resolvent point, and $\sigma_{\mathrm{ess}}(S_1)=\sigma_{\mathrm{ess}}(S_2)$. In particular this applies to $A$ and the operator of $q_A+q$ by taking $q_1=0$. The essential spectrum is the spectrum after removing isolated eigenvalues of finite multiplicity.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness of the operators does not require either form perturbation to be an operator on the domain of the original Hamiltonian.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): spectral square roots and their domains for a lower-semibounded self-adjoint operator.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to the Hilbert space.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): in the multiplication representation, for $\lambda\ge\lambda_0$ the change of shift has symbol $d_\lambda(t)=\sqrt{(t+\lambda_0)/(t+\lambda)}$ on $t\ge\gamma$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the multipliers $D_\lambda=d_\lambda(A)$ are contractions tending strongly to zero: apply dominated convergence to $|d_\lambda|^2$ against each finite scalar spectral measure.
- [Finite-rank approximation of compact operators](../finite-rank-approximation-of-compact-operators/exists-finite-rank-approx.md): approximate the compact representative $C_0$ at shift $\lambda_0$ by finite rank. Strong convergence of the contractions is uniform on a finite-dimensional unit ball, so $\|D_\lambda C_0D_\lambda\|\to0$. These are the shifted form representatives in (6.43).
- [Representation of a densely defined closed nonnegative form](../../spectral-theory/closed-nonnegative-form-representation.md): apply the representation to a sufficiently positive shift. The norm on the original form domain stays equivalent after adding the small bounded forms, and the inverse of the shifted operator is the half-resolvent factorization (6.44).
- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): the difference of the middle inverse factors in (6.44) is a compact operator multiplied on either side by bounded operators; the same remains true after the outer factors and a change of resolvent point.
- [Essential Spectrum add compact](../../../not-yet-classified/essential-spectrum/essential-spectrum-add-compact.md): at a common real point below both spectra the two bounded self-adjoint resolvents differ by a compact operator. Their nonzero spectral points correspond to those of the original operators by the reciprocal shift, preserving isolation and eigenspaces.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md): for the bounded self-adjoint resolvents the essential spectrum modulo compact operators excludes exactly the isolated eigenvalues of finite multiplicity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=189), AMS Graduate Studies in Mathematics 157 (2014), §6.5, Lemma 6.26 and Corollary 6.27, p. 177; definition (6.41), p. 174, Theorems 6.24–6.25 and (6.42)–(6.45), pp. 175–176. For the essential-spectrum implication see §6.4, Theorem 6.19, (6.35)–(6.36), pp. 171–172.
