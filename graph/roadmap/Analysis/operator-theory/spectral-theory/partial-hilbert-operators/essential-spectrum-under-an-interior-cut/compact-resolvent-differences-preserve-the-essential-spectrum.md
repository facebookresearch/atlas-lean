# Compact resolvent differences preserve the essential spectrum

**Theorem (Weyl; Teschl, §6.4, Theorem 6.19, pp. 171–172).** Let $A$ and $B$ be self-adjoint operators on the same complex Hilbert space $H$; their domains may differ. For $T=A,B$, let $\rho(T)$ denote its resolvent set and write $R_T(z)=(T-zI)^{-1}$ for $z\in\rho(T)$, where $I$ is the identity on $H$. If $R_A(z)-R_B(z)$ is compact for some $z\in\rho(A)\cap\rho(B)$, then $\sigma_{\rm ess}(A)=\sigma_{\rm ess}(B)$. Here $\sigma_{\rm ess}(T)$ is the spectrum of $T$ with its isolated eigenvalues of finite multiplicity removed (§6.4, p. 170).

**Proof.** Fix $\lambda\in\sigma_{\rm ess}(A)$ and take a singular Weyl sequence $u_n$ for $A$ at $\lambda$: the vectors lie in the domain of $A$, have norm one, converge weakly to zero, and satisfy $(A-\lambda I)u_n\to 0$ in norm. With $c=(\lambda-z)^{-1}$, the resolvent gives

$$
(R_A(z)-cI)u_n=-cR_A(z)(A-\lambda I)u_n\longrightarrow 0.
$$

The compact difference sends $u_n$ to zero in norm, so $(R_B(z)-cI)u_n\to 0$ in norm as well. Set $v_n=R_B(z)u_n$. These vectors lie in the domain of $B$, converge weakly to zero by boundedness of $R_B(z)$, and have norms tending to $|c|>0$. Moreover,

$$
(B-\lambda I)v_n=(z-\lambda)(R_B(z)-cI)u_n\longrightarrow 0.
$$

Normalizing $v_n$ for sufficiently large $n$ gives a singular Weyl sequence for $B$, so $\lambda\in\sigma_{\rm ess}(B)$. Interchanging $A$ and $B$ gives the reverse inclusion (Theorem 6.19, proof, p. 172).

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Weyl's criterion for the essential spectrum](../../spectrum-of-self-adjoint-operators/mem-essential-spectrum-iff-exists-singul.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=183), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.4, definition of the essential spectrum, p. 170; Lemma 6.17, pp. 170–171; Theorem 6.19 and proof, pp. 171–172.
