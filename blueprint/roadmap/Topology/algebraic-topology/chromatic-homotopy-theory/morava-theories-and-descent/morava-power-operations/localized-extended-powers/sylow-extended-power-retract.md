# The Sylow-subgroup extended-power retract

If $G\le\Sigma_m$ contains a $p$-Sylow subgroup, then $P_G(M)\to P_m(M)$ admits a section for every $E$-module $M$. The section is constructed before applying $L$.

## Proof sketch

For a subgroup $G\le H$ of index prime to $p$, the collapse
$\Sigma^\infty_+(H/G)_{(p)}\to\mathbb S_{(p)}$ splits in spectra with a
(naive) $H$-action. Its finite-set transfer is the diagonal under the
finite wedge–product equivalence. The composite of the transfer and the collapse
has underlying degree $[H:G]$, hence is an equivalence even as an $H$-object,
since equivalences there are detected on the underlying spectra. Precompose
the transfer with the inverse of this composite. Smashing diagonally with
$M^{\wedge_E m}$ and taking homotopy $H$-orbits gives the section, because
$(\Sigma^\infty_+(H/G)\wedge M^{\wedge_E m})_{hH}$ identifies with
$(M^{\wedge_E m})_{hG}$. Take $H=\Sigma_m$.

## Depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)

## Proof depends on

- [The prime-to-$p$ finite-set transfer splitting](prime-to-p-finite-set-transfer-splitting.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.10 and proof, p. 337 (arXiv v2 Proposition 3.18).
