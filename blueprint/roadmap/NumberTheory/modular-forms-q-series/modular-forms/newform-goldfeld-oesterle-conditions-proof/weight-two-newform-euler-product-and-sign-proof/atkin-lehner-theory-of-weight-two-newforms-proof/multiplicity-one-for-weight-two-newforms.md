# Multiplicity one for weight-two newforms

Let $N\ge1$ and let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$, so that $T_\ell f=a_\ell f$ for every prime $\ell\nmid N$. If a cusp form $g$ of weight $2$ on $\Gamma_0(N)$ lies in the new subspace and has the same $T_\ell$-eigenvalues as $f$, that is $T_\ell g=a_\ell g$ for every prime $\ell\nmid N$, then $g=a_1(g)\,f$, where $a_1(g)$ is the first $q$-coefficient of $g$.

The proof has four steps.

1. $h=g-a_1(g)f$ is new, satisfies $T_\ell h=a_\ell h$ for every prime $\ell\nmid N$, and has $a_1(h)=0$.
2. On $q$-expansions, $a_m(T_\ell h)=a_{m\ell}(h)+\ell\,a_{m/\ell}(h)$, with $a_{m/\ell}=0$ when $\ell\nmid m$. So $a_{m\ell}(h)=a_\ell\,a_m(h)-\ell\,a_{m/\ell}(h)$.
3. By strong induction on $n$, $a_n(h)=0$ for every $n$ coprime to $N$: for $n>1$, take a prime $\ell\mid n$ and apply step 2 with $m=n/\ell$.
4. By Atkin and Lehner's main lemma, $h$ is old. Being also new, $h=0$.

## Depends on

- [Is Gamma0 Newform](../../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [New Submodule Gamma0](../../../oldforms-and-level-raising/new-submodule-gamma0.md), for the new subspace
- [Hecke operator $T_p$ on cusp forms of level $N$](../../../../../not-yet-classified/hecke-operator/hecke-tlin.md), for $T_\ell$, $\ell\nmid N$
- [q-expansion coefficients](../../../fourier-expansions-of-modular-forms/q-coeff.md), for $a_1(g)$

## Proof depends on

- [Atkin and Lehner's main lemma](atkin-and-lehner-s-main-lemma.md), for "$h$ is old"
- [Old Submodule Gamma0](../../../oldforms-and-level-raising/old-submodule-gamma0.md) and [New Submodule Gamma0](../../../oldforms-and-level-raising/new-submodule-gamma0.md), for "only $0$ is both old and new", by the positivity of the Petersson pairing

## Sources

- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Theorem 3.4 and its proof, and Theorem 3.6 (the case $g=g^{\mathrm{new}}$ of its proof), for $\Gamma_1(N)$, https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §3, Proposition 4 and the proof of Theorem 6, https://arxiv.org/abs/math/9903131
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, the paragraph after Theorem 11.1.9 (statement), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
