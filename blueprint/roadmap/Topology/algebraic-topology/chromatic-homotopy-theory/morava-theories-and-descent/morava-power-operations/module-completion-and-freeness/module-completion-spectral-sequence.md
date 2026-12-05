# The module-completion spectral sequence

For any $E$-module spectrum $M$ there is a natural spectral sequence

$$E^2_{s,t}=(L_s\pi_*M)_t\Longrightarrow\pi_{s+t}LM,$$

with $d_r:E^r_{s,t}\to E^r_{s-r,t+r-1}$ and $E^2_{s,t}=0$ for $s>n$. It is conditionally and strongly convergent, with no bounded-below hypothesis on $M$.

## Proof sketch

Choose a length-$n$ graded free resolution $F_\bullet\to\pi_*M$;
the free terms need not have finite rank. Represent its successive
surjections onto syzygies by maps from wedges of suspensions of $E$, and
take successive cofibers. In tower degree $s$ the free term realizes
$\Sigma^s F_s$. After applying $L$, the homotopy of that term, desuspended
by $s$, is $L_0F_s$ by the free case of the generalized Moore-tower
calculation. The exact couple therefore has $E^1_{s,t}=(L_0F_s)_t$,
with the differential induced by the free resolution, so its next page
is $(L_s\pi_*M)_t$. The tower is finite with terminal zero, supplying
the convergence filtration of $\pi_*LM$. Comparison maps of free resolutions lift through the towers and give the natural spectral sequence from $E^2$ onward.

## Depends on

- [Derived maximal-ideal completion of coefficient modules](derived-maximal-ideal-completion.md)
- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Module page data of a spectral sequence](../../../../../../CategoryTheory/homological-algebra/module-spectral-sequences/module-spectral-sequence-page-data.md)

## Proof depends on

- [Derived completion on flat or finite modules](derived-completion-flat-and-finite.md)
- [Finite-length free resolutions over the Morava coefficient ring](regular-local-coefficient-free-resolution.md)
- [A free coefficient resolution is realized by an exact cofiber tower](free-coefficient-resolution-cofiber-tower.md)
- [K-local completion of a free module computes ordinary coefficient completion](free-morava-module-completion-homotopy.md)
- [Exact couples](../../../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.3, p. 335 (arXiv v2 Proposition 3.7).
- M. Hovey, [*Morava E-theory of filtered colimits*](https://www.ams.org/journals/tran/2008-360-01/home.html), Transactions of the American Mathematical Society 360 (2008), 369–382, Proposition 2.3.
- T. Barthel and M. Frankland, [*Completed power operations for Morava E-theory*](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Algebraic & Geometric Topology 15 (2015), 2065–2131, Proposition 3.12, p. 2079.
- M. Hovey, [*Some spectral sequences in Morava E-theory*](https://drewkh.folk.ntnu.no/hovey_ss.pdf), author manuscript dated March 1, 2004, Corollary 2.4, Proposition 2.7, and Theorem 3.1, pp. 12–15, for the explicit exact-couple construction.
- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, Proposition 7.10(e) and Proposition 8.4(c), pp. 44–46.
