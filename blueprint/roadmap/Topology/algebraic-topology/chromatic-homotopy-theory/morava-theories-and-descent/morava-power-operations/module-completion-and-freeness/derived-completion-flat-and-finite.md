# Derived completion on flat or finite modules

For $E_0$ complete regular local of dimension $n$, $L_sN=0$ for $s>n$. If $N$ is flat or finitely generated as a graded $E_*$-module, then $L_0N\cong\widehat N_{\mathfrak m}$ and $L_sN=0$ for $s>0$.

## Proof sketch

The local-homology comparison expresses $L_s$ as
$\operatorname{Ext}^{n-s}_{E_0}(H^n_{\mathfrak m}(E_0),-)$, with vanishing
for $s>n$. Its Tor-limit sequence gives the flat case: the positive Tor groups
vanish and the inverse limit in degree zero is ordinary completion. In the
finite case Artin–Rees makes completion exact on the finitely generated
syzygies of a finite-rank free resolution. Apply these arguments in both
parity components of the graded coefficient module.

## Depends on

- [Derived maximal-ideal completion of coefficient modules](derived-maximal-ideal-completion.md)

## Proof depends on

- [Local homology and the Tor-limit sequence](local-homology-comparison.md)
- [Artin–Rees lemma](../../../../../../RingTheory/local-rings/artin-rees-lemma.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.2, pp. 334–335 (arXiv v2 Proposition 3.6).
- M. Hovey and N. P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Memoirs of the American Mathematical Society 139 (1999), no. 666, Proposition A.1(b), Theorem A.2(b), (d), and Proposition A.4, pp. 84–86. Rezk’s reference to Theorem A.6(e) in the finite case uses closure under extensions and the vanishing on complete modules in A.6(b).
