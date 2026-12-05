# Weight-two newforms are $U_p$-eigenforms

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$. For every prime $p\mid N$, $U_pf=a_pf$; hence $f$ is a normalized eigenform of weight $2$ on $\Gamma_0(N)$, an eigenform of every $T_\ell$ ($\ell\nmid N$) and every $U_p$ ($p\mid N$) with $a_1=1$. That $f$ is also an eigenform of the Fricke involution is the [Fricke eigenvalue of a newform](../../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md).

For every $N$, this is the first clause of Stein's Theorem 11.1.10 ($f|U^N_q=a_qf$ for $q\mid N$), with trivial character and $k=2$. For squarefree $N$ it is proved as follows. Fix $p\mid N$. The form $U_pf$ is new, and since $U_p$ commutes with every $T_\ell$, $\ell\nmid N$, it satisfies $T_\ell(U_pf)=a_\ell\,U_pf$; multiplicity one gives $U_pf=a_1(U_pf)\,f$, and $a_1(U_pf)=a_p(f)$ by the action of $U_p$ on $q$-expansions. This is the argument of Corato's Corollary 3.7, given that $U_p$ preserves the new space.

## Depends on

- [Is Gamma0 Newform](../../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $U_p$
- [Normalized eigenform of weight 2 on Γ0(N)](../../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the conclusion

## Proof depends on

- [Multiplicity one for weight-two newforms](multiplicity-one-for-weight-two-newforms.md), for "a new $T_\ell$-eigenvector with the eigenvalues of $f$ is a multiple of $f$"
- [$U_p$ and the Fricke involution preserve the new subspace](u-p-and-fricke-preserve-the-new-subspace.md), for $U_pf$ being new when $N$ is squarefree
- [$T_p$ and $U_q$ commute](../../../the-hecke-algebra-of-cusp-forms-on-n/hecke-tlin-hecke-ulin-comm.md), for $T_\ell U_p=U_pT_\ell$
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $a_1(U_pf)=a_p(f)$

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, Theorem 11.1.10(1), p. 96 (the statement, for every level), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 3.7 and its proof, p. 4 (the argument, for $\Gamma_1(N)$), https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
