# A finite-pd image in a periodic projective complex is projective

Let $A_0\xrightarrow f A_1\xrightarrow g A_2\xrightarrow h A_0$ be an exact three-periodic complex of projective A-modules. Put J=im(g)=coker(f). If J has finite projective dimension, then J is projective.

## Proof sketch

With I=im(f), H=im(h), use $0\to I\to A_1\to J\to0$, $0\to H\to A_0\to I\to0$ and $0\to J\to A_2\to H\to0$. For q>=1 these give $\operatorname{Ext}^q(J,N)=\operatorname{Ext}^{q+1}(H,N)=\operatorname{Ext}^{q+2}(I,N)=\operatorname{Ext}^{q+3}(J,N)$. Iterate q=1 beyond finite pd. Then Ext^1(J,N)=0 for every N, which characterizes projectivity in the module category.

## Depends on

## Proof depends on

- [Ext shifts across a projective middle term](projective-middle-ext-dimension-shift.md)
- [Projective dimension of an object](../../../../../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)

## Sources

- C.A.Weibel, The K-book, GSM 145, AMS 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Projective dimension and Ext criterion; the three-periodic conclusion is this explicit derived proof.
