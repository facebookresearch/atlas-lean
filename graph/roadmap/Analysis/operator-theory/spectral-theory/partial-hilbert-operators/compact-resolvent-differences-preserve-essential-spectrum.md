# Compact resolvent differences preserve the essential spectrum of self-adjoint operators

**Theorem (Teschl, Theorem 6.19).** Let $S$ and $T$ be self-adjoint operators on the same separable complex Hilbert space $H$, with domains $D(S)$ and $D(T)$, respectively. Suppose $z\in\mathbb C$ lies in both resolvent sets and the difference $(S-zI)^{-1}-(T-zI)^{-1}$ is compact on $H$, where $I$ is the identity. Then

$$\sigma_{\mathrm{ess}}(S)=\sigma_{\mathrm{ess}}(T),$$

where the essential spectrum of each operator is its spectrum with the isolated eigenvalues of finite multiplicity removed.

## Proof

Take $\lambda\in\sigma_{\mathrm{ess}}(S)$ and a singular Weyl sequence $(u_n)$ for $S$ at $\lambda$. Put $R_S=(S-zI)^{-1}$, $R_T=(T-zI)^{-1}$, and $c=(\lambda-z)^{-1}$; the scalar is defined because $z$ is in the resolvent set of $S$. On $D(S)$ the resolvent equation gives

$$(R_S-cI)u_n=(z-\lambda)^{-1}R_S(S-\lambda I)u_n\to 0$$

in norm. The compact difference $R_T-R_S$ sends the weakly null sequence $(u_n)$ to a norm-null sequence. Thus $(R_T-cI)u_n\to 0$ in norm as well.

Set $v_n=R_Tu_n$. These vectors lie in $D(T)$ and are weakly null because $R_T$ is bounded. The resolvent equation now gives $(T-\lambda I)v_n=(z-\lambda)(R_T-cI)u_n\to 0$ in norm. Since $v_n-cu_n\to 0$ in norm, $\|v_n\|\to |c|>0$. Normalizing the tail of $(v_n)$ gives a singular Weyl sequence for $T$ at $\lambda$. This proves one inclusion, and exchanging $S$ and $T$ gives the other.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the inverses are bounded on $H$ and take values in the respective operator domains.

## Proof depends on

- [Weyl’s criterion for the essential spectrum of a self-adjoint operator](weyl-criterion-for-unbounded-self-adjoint-operators.md): use the criterion first for $S$ and then for $T$ after mapping into $D(T)$ and normalizing.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=183), second edition, AMS Graduate Studies in Mathematics 157, §6.4, Theorem 6.19 and proof, (6.35)–(6.36), pp. 171–172. The compactness step uses Lemma 6.9(iii), as in the argument preceding (6.34), p. 171.
