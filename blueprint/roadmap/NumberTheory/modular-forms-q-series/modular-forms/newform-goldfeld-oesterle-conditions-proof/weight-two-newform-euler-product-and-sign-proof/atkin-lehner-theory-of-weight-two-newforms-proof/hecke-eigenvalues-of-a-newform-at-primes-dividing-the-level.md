# Hecke eigenvalues of a newform at primes dividing the level

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$, and let $p$ be a prime dividing $N$. If $p^2\mid N$ then $a_p=0$. If $p\parallel N$ then $a_p\in\{1,-1\}$; more precisely $a_p=-w_p$, where $w_p\in\{\pm1\}$ is the eigenvalue of the Atkin–Lehner involution $W_p$ on $f$.

Let $\mathrm{Tr}:S_2(\Gamma_0(N))\to S_2(\Gamma_0(N/p))$ be the trace. Up to a positive constant it is the Petersson adjoint of the inclusion of $S_2(\Gamma_0(N/p))$, so $\mathrm{Tr}\,h=0$ for every new form $h$, in particular for $f$ and for $W_Nf$.

1. If $p^2\mid N$, then $U_pf$ is a multiple of $\mathrm{Tr}(W_Nf)$ slashed by $W_{N/p}$, so $U_pf=0$; as $U_pf=a_pf$ and $a_1=1$, $a_p=0$.
2. If $p\parallel N$, the Atkin–Lehner involution $W_p$ preserves the new space, commutes with the $T_\ell$, $\ell\nmid N$, and squares to the identity, so $W_pf=w_pf$ with $w_p=\pm1$ by multiplicity one, as for the Fricke involution. The identity $\mathrm{Tr}\,h=h+p^{1-k/2}U_pW_ph$ in weight $k=2$ then gives $U_pW_pf=-f$, so $a_pw_p=-1$.

## Depends on

- [Old and new subspaces of cusp forms on Γ0(N)](old-and-new-subspaces-of-cusp-forms-on-gamma0.md), for normalized newforms
- [q-expansion coefficients](../../../fourier-expansions-of-modular-forms/q-coeff.md), for $a_p$
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for $W_p$

## Proof depends on

- [Newforms are $U_p$- and Fricke eigenforms](newforms-are-u-p-and-fricke-eigenforms.md), for $U_pf=a_pf$
- [$U_p$ and the Fricke involution preserve the new subspace](u-p-and-fricke-preserve-the-new-subspace.md), for the new space being stable under $U_p$ and $W_N$
- [Multiplicity one for weight-two newforms](multiplicity-one-for-weight-two-newforms.md), for $W_pf=w_pf$
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $U_p$
- [Petersson inner product of cusp forms](../../../petersson-inner-product/petersson.md), for the trace as an adjoint

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, p. 96: the trivial-character case of Theorem 11.1.10(2)(b), which is printed for a character modulo $MN/q$ and reads, with trivial character, $a_q=0$ if $q^2\mid MN$ and $a_q^2=q^{k-2}$ if $q^2\nmid MN$ (the paragraph before the theorem attributes it to Li); and Remark 11.1.7 (the new subspace as an intersection of kernels of trace maps), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level, with applications to Monsky's Hecke-stable filtration* (2022), §3.3.1, p. 6 (the statement $a_\ell(f)=-\varepsilon(f)\ell^{(k-2)/2}$); §4, equation (4.2), p. 8 (the trace identity); Proposition 6.3, pp. 11–12, https://par.nsf.gov/servlets/purl/10319126
