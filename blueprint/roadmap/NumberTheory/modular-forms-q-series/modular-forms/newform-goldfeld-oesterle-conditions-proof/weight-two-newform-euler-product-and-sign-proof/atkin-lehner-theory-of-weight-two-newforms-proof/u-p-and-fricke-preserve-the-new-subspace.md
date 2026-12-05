# $U_p$ and the Fricke involution preserve the new subspace

Let $N\ge1$ be squarefree. For every prime $p\mid N$, the Hecke operator $U_p$ on $S_2(\Gamma_0(N))$ maps $S_2(\Gamma_0(N))^{\mathrm{new}}$ into itself. The Fricke involution $W_N$, $(W_Nf)(\tau)=N^{-1}\tau^{-2}f(-1/(N\tau))$, that is $f|_2\begin{pmatrix}0&-1\\N&0\end{pmatrix}$ with the $\det^{k/2}$ normalization, also maps $S_2(\Gamma_0(N))^{\mathrm{new}}$ into itself, and it commutes with the Hecke operators $T_\ell$, $\ell\nmid N$.

The proof has five steps; for $p\mid N$, $W_p$ is the Atkin–Lehner involution at $p$, the slash by a matrix $\begin{pmatrix}p\beta&1\\N\gamma&p\end{pmatrix}$ with $p^2\beta-N\gamma=p$.

1. $W_N$ commutes with $T_\ell$ for $\ell\nmid N$: it normalizes $\Gamma_0(N)$ and conjugates $\mathrm{diag}(1,\ell)$ to $\mathrm{diag}(\ell,1)$, and these give the same double coset of $\Gamma_0(N)$ when $\ell\nmid N$.
2. $W_N$ and $W_p$ map old forms to old forms. For $W_N$: for $g\in S_2(\Gamma_0(R))$ and $dR\mid N$, $W_N(g(d\tau))$ is a constant multiple of $(W_Rg)\big(\tfrac{N}{dR}\tau\big)$, by a $2\times2$ matrix identity. For $W_p$: the old space is the sum, over the primes $q\mid N$, of $S_2(\Gamma_0(N/q))$ and of the forms $g(q\tau)$ with $g\in S_2(\Gamma_0(N/q))$. For $q=p$, $W_p$ maps $g$ to a constant multiple of $g(p\tau)$ and $g(p\tau)$ to a constant multiple of $g$. For $q\ne p$, the matrix of $W_p$ and its conjugate $\begin{pmatrix}p\beta&q\\(N/q)\gamma&p\end{pmatrix}$ by $\mathrm{diag}(q,1)$ are Atkin–Lehner matrices at $p$ for the level $N/q$, so $W_p$ maps $S_2(\Gamma_0(N/q))$ into itself and $g(q\tau)$ to a constant multiple of $h(q\tau)$ with $h\in S_2(\Gamma_0(N/q))$.
3. $W_N$ is an involution on $S_2(\Gamma_0(N))$ and is unitary for the Petersson product, hence self-adjoint, so by step 2 it preserves the orthogonal complement of the old space.
4. $U_p$ maps old forms to old forms: $U_p(g(d\tau))=g(\tfrac dp\tau)$ if $p\mid d$; $U_p(g(d\tau))=(U_pg)(d\tau)$ if $p\nmid d$ and $p\mid R$; and $U_p(g(d\tau))=(T_pg)(d\tau)-p\,g(pd\tau)$ if $p\nmid dR$, using $pdR\mid N$.
5. For squarefree $N$, the Petersson adjoint of $U_p$ on $S_2(\Gamma_0(N))$ is $W_pU_pW_p^{-1}$, and $W_p$ is an involution; by steps 2 and 4 this adjoint preserves the old space, so that $U_p$ preserves the new space.

## Depends on

- [New Submodule Gamma0](../../../oldforms-and-level-raising/new-submodule-gamma0.md), for the new subspace
- [Hecke operator $U_p$, $p \mid N$](../../../../../not-yet-classified/hecke-operator/hecke-ulin.md), for $U_p$
- [Fricke involution on forms of level $N$](../../../the-fricke-involution-on-modular-forms-of-level/fricke.md), for $W_N$
- [Hecke operator $T_p$ on cusp forms of level $N$](../../../../../not-yet-classified/hecke-operator/hecke-tlin.md), for $T_\ell$, $\ell\nmid N$

## Proof depends on

- [Old Submodule Gamma0](../../../oldforms-and-level-raising/old-submodule-gamma0.md), for the old subspace
- [Petersson inner product of cusp forms](../../../petersson-inner-product/petersson.md), for adjoints and orthogonal complements
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for the spanning set of the old subspace
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for the matrix identities relating $W_N$ and $W_p$ at level $N$ to the Atkin–Lehner operators at lower levels

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, §11.1, pp. 95–96: the old and new subspaces (Definitions 11.1.2 and 11.1.6) and the Atkin–Lehner operators $W_q$, https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Lemma 2.5 and Corollary 2.6 (the anemic Hecke algebra preserves the new space), pp. 2–3, https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ0(m)*, arXiv:1503.02767v1 (2015), §5.1 ($N$ squarefree): the decomposition (1) of the old space (p. 19), Lemma 5.6 (p. 21), and Proposition 5.7 with its proof (pp. 22–23), which gives $\langle T_p f,g\rangle=\langle f,T_p^*g\rangle$ and $f|W_p^{-1}T_pW_p=T_p^*(f)$, that is $T_p^*=W_pT_pW_p^{-1}$, with $W_p$ an involution, https://arxiv.org/abs/1503.02767
