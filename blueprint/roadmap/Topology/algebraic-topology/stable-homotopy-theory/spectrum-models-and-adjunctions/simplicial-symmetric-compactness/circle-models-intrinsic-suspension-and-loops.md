# The circle models intrinsic suspension and loops

In the localization of the pointed simplicial Hovey–Shipley–Smith model,
let $L\dashv R$ be derived smash and function spectrum with $F_0S^1$.
There are natural equivalences $a:L\to\Sigma$ and $b:\Omega\to R$,
where $\Sigma X=0\sqcup_X0$ and $\Omega Y=0\times_Y0$. With the same order
of the two zero arms in both diagrams, $b$ is the right mate of $a$.
In particular the derived and intrinsic adjunction maps agree by

$$
R(a_X)\circ\eta^L_X\simeq b_{\Sigma X}\circ\eta^\Sigma_X,
\qquad
\epsilon^\Sigma_Y\circ a_{\Omega Y}\simeq\epsilon^L_Y\circ L(b_Y).
$$

## Proof sketch

Let $D=(\Delta[1],1)$ be the contractible interval pointed at vertex $1$.
The inclusion $S^0\to D$ takes the nonbasepoint to vertex $0$ and has
quotient the literal HSS circle $\Delta[1]/\partial\Delta[1]$. With
$K=F_0D$ this gives a cofibration $\mathbb S\to K$ and a trivial
cofibration $0\to K$. HSS Definition 2.2.5 identifies smash with a free
level-zero spectrum with the pointed simplicial tensor.

For cofibrant $A$, smashing the quotient square with $A$ gives the
pushout of $A\wedge K\leftarrow A\to0$. The first arm is a cofibration
and $A\wedge K\to0$ is a weak equivalence by the pushout-product axiom.
The dual of Cisinski Corollary 7.5.20 makes this a localized pushout;
the map of spans collapsing $A\wedge K$ defines $a$. For fibrant $B$,
restriction gives a stable fibration $P_B=\operatorname{Hom}(K,B)\to B$,
and $P_B\to0$ is a trivial fibration by HSS Corollary 5.3.9(1). The
point-set circle cotensor is $P_B\times_B0$, a localized pullback by
Corollary 7.5.20. The zero map $0\to P_B$ **over** $B$ defines $b$;
the collapse $P_B\to0$ is not the comparison over $B$. Both comparisons
are equivalences of the resulting cones, natural after localization.

For cofibrant $A$ and fibrant $B$, put $M=\operatorname{Map}(A,B)$,
pointed by the zero map. The simplicial adjunction identifies the two
restriction maps into $M$ with evaluation at vertex $0$ on
$\operatorname{Map}_*(D,M)$, whose vertex $1$ is the basepoint. In each
case the inserted point is the **same constant zero path**, and the
fiber is $\operatorname{Map}_*(S^1,M)$. The intrinsic transpose uses the
same homotopy pullback of the two zero points into $M$. Thus the
transpose of $u\circ a_X$ for $u:\Sigma X\to Y$ is $b_Y$ composed with
the intrinsic transpose of $u$. The identity of $\Sigma X$ and the
intrinsic counit give the two displayed formulas, respectively.

## Depends on

- [The category of spectra](../../spectra.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)
- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)
- [The smash–function-spectrum adjunction](../smash-function-adjunction.md)
- [Suspension and loops in a pointed infinity-category](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/pointed-suspension-loop-adjunction.md)

## Expansion

Construct the natural pointed cylinder/path mapping comparison and its mates.

## Sources

The comparison specializes the cited model-diagram and mate constructions to the specified pointed interval.

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000), 149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), §1.2 p. 154, Definition 2.2.5 and Proposition 2.2.7 p. 163, Corollary 2.2.11 p. 164, Proposition 3.4.2 and Corollaries 5.3.8–9.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [source edition](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.5.18 and Corollary 7.5.20 and their duals pp. 380–381, Theorem 7.5.30 pp. 385–386 and Proposition 7.10.13 p. 416.
- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [source edition](https://emilyriehl.github.io/files/elements.pdf), Proposition 4.1.1, Definition 4.4.3 and Proposition 4.4.4 pp. 119–120, and Appendix B.3.3–B.3.6 pp. 427–428.
- Jacob Lurie, Higher Algebra, September 2017 — [source edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Theorem 1.3.4.20, the simplicial-nerve computation of mapping spaces in the same localization.
