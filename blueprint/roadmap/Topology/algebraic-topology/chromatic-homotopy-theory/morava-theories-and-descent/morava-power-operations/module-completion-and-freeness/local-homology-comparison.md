# Local homology and the Tor-limit sequence

Let $(R,\mathfrak m)$ be a complete Noetherian regular local ring of
Krull dimension $n$, and let $N$ be an arbitrary $R$-module. For the left
derived functors $L_s$ of $\mathfrak m$-adic completion there are natural
comparisons

$$
L_sN\cong \operatorname{Ext}^{n-s}_R(H^n_{\mathfrak m}(R),N),\qquad
0\longrightarrow\varprojlim_a^1\operatorname{Tor}_{s+1}^R(R/\mathfrak m^a,N)
\longrightarrow L_sN\longrightarrow
\varprojlim_a\operatorname{Tor}_s^R(R/\mathfrak m^a,N)\longrightarrow 0.
$$

The map at $s=0$ on the right is the comparison with ordinary completion.

## Proof sketch

Take the stable Koszul complex on a regular system of parameters,
using one factor $[R\to R[1/x]]$ for each parameter $x$. Its
projective model computes local homology by applying $\operatorname{Hom}_R(-,N)$.
The complex has cohomology only in degree $n$, so reversing its indices gives
a projective resolution of $H^n_{\mathfrak m}(R)$. Alternatively compute
with the tower of Koszul complexes on powers of the parameters. Such
parameter ideals are cofinal with the powers of $\mathfrak m$, and the
countable derived-limit sequence gives the displayed Tor comparison.

## Depends on

- [Adically complete modules](../../../../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)
- [Regular sequence](../../../../../../RingTheory/local-rings/regular-sequence.md)

## Proof depends on

- [Milnor sequences for derived limits](../../../../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md)

## Sources

- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, Appendix A.2, especially Theorem A.2(a), (b), (d), pp. 84–86.
