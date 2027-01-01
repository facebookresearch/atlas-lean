# Convergence for finite filtered cochain complexes

Let $\mathcal A$ be an abelian category (an additive category in which all kernels and cokernels exist and, for every
morphism $f$, the natural map $\operatorname{Coim}(f)\to\operatorname{Im}(f)$ is an isomorphism) and let $(K^\bullet,F)$ be a
[filtered complex](../filtered-complexes.md) of $\mathcal A$ with a decreasing
filtration that is finite on every $K^n$. Write $(E_r,d_r)_{r\geq0}$ for the
associated [spectral sequence](../../pages-and-indexing.md).

With these hypotheses the pages form a bounded spectral sequence that converges to the graded cohomology $H^*(K^\bullet)$. In every degree $n$ the filtration that $F$ induces on $H^n(K^\bullet)$ has only finitely many steps, from $H^n(K^\bullet)$ down to $0$.

## Depends on

- [Filtered complexes](../filtered-complexes.md)
- [Spectral sequence pages and indexing](../../pages-and-indexing.md)

## Proof depends on

- [Filtered complexes](../filtered-complexes.md)

## Expansion

- Define a finite filtration: a filtration $F$ on an object $A$ is finite if there exist $n,m$ with $F^nA=A$ and $F^mA=0$ (The Stacks Project, Definition 12.19.1, tag 0121, item (7)).
- Define the induced filtration $F^pH^n(K^\bullet)=\operatorname{Im}(H^n(F^pK^\bullet)\to H^n(K^\bullet))$ (The Stacks Project, Definition 12.24.5, tag 012P).
- Define the graded parts $\operatorname{gr}^pA=F^pA/F^{p+1}A$ of a filtered object $A$ (The Stacks Project, Section 12.19).
- Prove that $\operatorname{gr}^pH^n(K^\bullet)=\frac{\ker(d)\cap F^pK^n}{\ker(d)\cap F^{p+1}K^n+\operatorname{Im}(d)\cap F^pK^n}$ (stated without proof in The Stacks Project, after Definition 12.24.5, tag 012P).
- Define a bounded spectral sequence: for all $n$ there are only finitely many nonzero $E_{r_0}^{p,n-p}$ (The Stacks Project, Definition 12.24.7, tag 0BDU).
- Define a spectral sequence bounded below: for all $n$ there is $b=b(n)$ with $E_{r_0}^{p,n-p}=0$ for $p\geq b$ (The Stacks Project, Definition 12.24.7, tag 0BDU).
- Define a regular spectral sequence: for all $p,q$ there is $b=b(p,q)$ with $d_r^{p,q}=0$ for $r\geq b$ (The Stacks Project, Definition 12.24.7, tag 0BDU).
- Define the limit $E_\infty=Z_\infty/B_\infty$ of a spectral sequence, when the intersection $Z_\infty=\bigcap_rZ_r$ and the union $B_\infty=\bigcup_rB_r$ of the subobjects $Z_r$ and $B_r$ of its initial page exist (The Stacks Project, Definition 12.20.2, tag 011O).
- Define $Z_\infty^{p,q}=\bigcap_r\bigl(F^pK^{p+q}\cap d^{-1}(F^{p+r}K^{p+q+1})+F^{p+1}K^{p+q}\bigr)/F^{p+1}K^{p+q}$, when this intersection exists (The Stacks Project, proof of Lemma 12.24.6, tag 012Q).
- Define $B_\infty^{p,q}=\bigcup_r\bigl(F^pK^{p+q}\cap d(F^{p-r+1}K^{p+q-1})+F^{p+1}K^{p+q}\bigr)/F^{p+1}K^{p+q}$, when this union exists (The Stacks Project, proof of Lemma 12.24.6, tag 012Q).
- Define weak convergence to $H^*(K^\bullet)$: $\operatorname{gr}^pH^n(K^\bullet)=E_\infty^{p,n-p}$ via Lemma 12.24.6 for all $p,n$ (The Stacks Project, Definition 12.24.9, tag 012U).
- Define abutment to $H^*(K^\bullet)$: weak convergence with $\bigcap_pF^pH^n(K^\bullet)=0$ and $\bigcup_pF^pH^n(K^\bullet)=H^n(K^\bullet)$ for all $n$ (The Stacks Project, Definition 12.24.9, tag 012U).
- Define convergence to $H^*(K^\bullet)$: regular and abutment with $H^n(K^\bullet)=\lim_pH^n(K^\bullet)/F^pH^n(K^\bullet)$ for every $n$ (The Stacks Project, Definition 12.24.9, tag 012U).
- Prove that if $Z_\infty^{p,q}$ and $B_\infty^{p,q}$ exist, then the limit $E_\infty$ exists with $E_\infty^{p,q}=Z_\infty^{p,q}/B_\infty^{p,q}$ (The Stacks Project, Lemma 12.24.6(1), tag 012Q).
- Prove that $\operatorname{gr}^pH^n(K^\bullet)$ is a subquotient of $E_\infty^{p,n-p}$ (The Stacks Project, Lemma 12.24.6(2), tag 012Q).
- Prove that a bounded spectral sequence is bounded below (The Stacks Project, Lemma 12.24.8(3), tag 0BDV).
- Prove that a spectral sequence that is bounded below is regular (The Stacks Project, Lemma 12.24.8(4), tag 0BDV).
- Prove that the associated spectral sequence weakly converges to $H^*(K^\bullet)$ if and only if for every $p,q$, with $n=p+q$, there is equality in $\ker(d)\cap F^pK^n+F^{p+1}K^n=\bigcap_r(F^pK^n\cap d^{-1}(F^{p+r}K^{n+1})+F^{p+1}K^n)$ and $\bigcup_r(F^pK^n\cap d(F^{p-r+1}K^{n-1})+F^{p+1}K^n)=\operatorname{Im}(d)\cap F^pK^n+F^{p+1}K^n$ (The Stacks Project, Lemma 12.24.10(1), tag 012V).
- Prove that the associated spectral sequence abuts to $H^*(K^\bullet)$ if and only if it weakly converges and $\bigcap_p(\ker(d)\cap F^pK^n+\operatorname{Im}(d)\cap K^n)=\operatorname{Im}(d)\cap K^n$ and $\bigcup_p(\ker(d)\cap F^pK^n+\operatorname{Im}(d)\cap K^n)=\ker(d)\cap K^n$ (The Stacks Project, Lemma 12.24.10(2), tag 012V).

## Sources

- The Stacks Project, version `a04446e57ec1fbc252a871afcec7752fb2807b14` (28 July 2026), [Lemma 12.24.11, tag 012W](https://stacks.math.columbia.edu/tag/012W), parts (1)–(3) and their proof.
- The Stacks Project, at the same version, [Definition 12.19.1, tag 0121](https://stacks.math.columbia.edu/tag/0121), items (1), (2), and (7), and [Definition 12.24.1, tag 012L](https://stacks.math.columbia.edu/tag/012L).
- The Stacks Project, at the same version, [Definition 12.24.5, tag 012P](https://stacks.math.columbia.edu/tag/012P) and the cohomology filtration and associated graded formulas following it; [Definition 12.24.7, tag 0BDU](https://stacks.math.columbia.edu/tag/0BDU); and [Definition 12.24.9, tag 012U](https://stacks.math.columbia.edu/tag/012U).
- The Stacks Project, at the same version, [Lemma 12.24.6, tag 012Q](https://stacks.math.columbia.edu/tag/012Q), [Lemma 12.24.8, tag 0BDV](https://stacks.math.columbia.edu/tag/0BDV), and [Lemma 12.24.10, tag 012V](https://stacks.math.columbia.edu/tag/012V).
- The Stacks Project, at the same version, [Definition 12.5.1, tag 0109](https://stacks.math.columbia.edu/tag/0109), and [Definition 12.20.2, tag 011O](https://stacks.math.columbia.edu/tag/011O).
