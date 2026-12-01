# $U_p$ and the Fricke involution preserve the new subspace

Let $N\ge1$. For every prime $p\mid N$, the Hecke operator $U_p$ on $S_2(\Gamma_0(N))$ maps $S_2(\Gamma_0(N))^{\mathrm{new}}$ into itself. The Fricke involution $W_N$, $(W_Nf)(\tau)=N^{-1}\tau^{-2}f(-1/(N\tau))$, that is $f|_2\begin{pmatrix}0&-1\\N&0\end{pmatrix}$ with the $\det^{k/2}$ normalization, also maps $S_2(\Gamma_0(N))^{\mathrm{new}}$ into itself, and it commutes with the Hecke operators $T_\ell$, $\ell\nmid N$.

The proof has five steps.

1. $W_N$ commutes with $T_\ell$ for $\ell\nmid N$: it normalizes $\Gamma_0(N)$ and conjugates $\mathrm{diag}(1,\ell)$ to $\mathrm{diag}(\ell,1)$, and these give the same double coset of $\Gamma_0(N)$ when $\ell\nmid N$.
2. $W_N$ maps old forms to old forms: for $g\in S_2(\Gamma_0(R))$ and $dR\mid N$, $W_N(g(d\tau))$ is a constant multiple of $(W_Rg)\big(\tfrac{N}{dR}\tau\big)$, by a $2\times2$ matrix identity.
3. $W_N$ is an involution on $S_2(\Gamma_0(N))$ and is unitary for the Petersson product, hence self-adjoint, so by step 2 it preserves the orthogonal complement of the old space.
4. $U_p$ maps old forms to old forms: $U_p(g(d\tau))=g(\tfrac dp\tau)$ if $p\mid d$; $U_p(g(d\tau))=(U_pg)(d\tau)$ if $p\nmid d$ and $p\mid R$; and $U_p(g(d\tau))=(T_pg)(d\tau)-p\,g(pd\tau)$ if $p\nmid dR$, using $pdR\mid N$.
5. The Petersson adjoint of $U_p$ on $S_2(\Gamma_0(N))$ is $W_NU_pW_N^{-1}$, which preserves the old space by steps 2 and 4, so that $U_p$ preserves the new space.

## Depends on

- [Old and new subspaces of cusp forms on Γ0(N)](old-and-new-subspaces-of-cusp-forms-on-gamma0.md), for the new subspace
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $U_p$
- [Fricke involution on forms of level $N$](../../../the-fricke-involution-on-modular-forms-of-level/fricke.md), for $W_N$
- [Hecke operator $T_p$ on cusp forms of level $N$](../../../../../not-yet-classified/hecke-operator/hecke-tlin.md), for $T_\ell$, $\ell\nmid N$

## Proof depends on

- [Petersson inner product of cusp forms](../../../petersson-inner-product/petersson.md), for adjoints and orthogonal complements
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for the spanning set of the old subspace
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for the matrix identities relating $W_N$ at level $N$ to $W_R$ at level $R$

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, §11.1, pp. 95–96: the old and new subspaces (Definitions 11.1.2 and 11.1.6) and the Atkin–Lehner operators $W_q$, https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Lemma 2.5 and Corollary 2.6 (the anemic Hecke algebra preserves the new space), pp. 2–3, https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ0(m)*, arXiv:1503.02767v1 (2015), Proposition 5.7 and its proof, pp. 22–23 (the adjoint relation $T_p^*=W_pT_pW_p^{-1}$ for $p\parallel N$, $N$ squarefree), https://arxiv.org/abs/1503.02767
