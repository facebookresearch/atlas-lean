# Newforms are $U_p$- and Fricke eigenforms

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$.

1. For every prime $p\mid N$, $U_pf=a_pf$; hence $f$ is a normalized eigenform of weight $2$ on $\Gamma_0(N)$, an eigenform of every $T_\ell$ ($\ell\nmid N$) and every $U_p$ ($p\mid N$) with $a_1=1$.
2. There is $\varepsilon\in\{-1,1\}$ with $W_Nf=-\varepsilon f$, where $(W_Nf)(\tau)=N^{-1}\tau^{-2}f(-1/(N\tau))$; equivalently, $f(-1/(N\tau))=-\varepsilon N\tau^2f(\tau)$ for all $\tau$ in the upper half-plane.

Fix $p\mid N$. The form $U_pf$ is new, and since $U_p$ commutes with every $T_\ell$, $\ell\nmid N$, it satisfies $T_\ell(U_pf)=a_\ell\,U_pf$; multiplicity one gives $U_pf=a_1(U_pf)\,f$, and $a_1(U_pf)=a_p(f)$ by the action of $U_p$ on $q$-expansions. Likewise $W_Nf$ is new and a $T_\ell$-eigenvector with eigenvalue $a_\ell$: $W_N$ commutes with $T_\ell$ for $\ell\nmid N$ on $S_2(\Gamma_0(N))$, as $W_NT_\ell W_N^{-1}$ is the Petersson adjoint of the self-adjoint $T_\ell$. So $W_Nf=cf$, and $c^2=1$ because $W_N^2$ is the identity in weight $2$ (the matrix $\begin{pmatrix}0&-1\\N&0\end{pmatrix}^2=-N\cdot I$ acts trivially); put $\varepsilon=-c$. This is the argument of Corato's Corollary 3.7 for item 1, given that $U_p$ preserves the new space, with the Fricke involution in place of $U_p$ for item 2.

## Depends on

- [Old and new subspaces of cusp forms on Γ0(N)](old-and-new-subspaces-of-cusp-forms-on-gamma0.md), for normalized newforms
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $U_p$
- [Fricke involution on forms of level $N$](../../../the-fricke-involution-on-modular-forms-of-level/fricke.md), for $W_N$
- [Normalized eigenform of weight 2 on Γ0(N)](../../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the conclusion of item 1

## Proof depends on

- [Multiplicity one for weight-two newforms](multiplicity-one-for-weight-two-newforms.md), for "a new $T_\ell$-eigenvector with the eigenvalues of $f$ is a multiple of $f$"
- [$U_p$ and the Fricke involution preserve the new subspace](u-p-and-fricke-preserve-the-new-subspace.md), for $U_pf$ and $W_Nf$ being new
- [$T_p$ and $U_q$ commute](../../../the-hecke-algebra-of-cusp-forms-on-n/hecke-tlin-hecke-ulin-comm.md), for $T_\ell U_p=U_pT_\ell$
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $a_1(U_pf)=a_p(f)$
- [Fricke involution on forms of level $N$](../../../the-fricke-involution-on-modular-forms-of-level/fricke.md), for $W_N^2=\mathrm{id}$ in weight $2$
- [Petersson inner product of cusp forms](../../../petersson-inner-product/petersson.md), for the adjoint relation behind $W_NT_\ell=T_\ell W_N$

## Sources

- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 3.7 and its proof, p. 4 (the argument of item 1, for $\Gamma_1(N)$), https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, Theorem 11.1.10(1), p. 96 (statement; the paragraph before the theorem attributes it to Li), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
