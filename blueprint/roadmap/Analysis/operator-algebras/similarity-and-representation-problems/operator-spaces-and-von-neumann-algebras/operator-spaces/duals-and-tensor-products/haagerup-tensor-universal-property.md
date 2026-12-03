# Universal property of the Haagerup tensor product

For operator spaces E,F and a complete operator space G, a bilinear map b:E×F→G whose
matrix-multiplication amplifications are uniformly bounded linearizes uniquely to a
completely bounded map E⊗hF→G with the same norm. The bilinear norm here is the
Christensen–Sinclair convention, not the jcb norm.

## Proof sketch

Use the Haagerup factorization u=x odot y. Applying the linearization gives the
matrix-multiplication amplification of b on x,y, bounded by its CS norm times
||x||||y||. Taking the factorization infimum and then testing on elementary matrix
products gives equality of norms.

## Depends on

- [Haagerup operator-space tensor product](haagerup-tensor-product.md)
- [Christensen–Sinclair completely bounded bilinear forms](../../../../../banach-spaces/geometry-of-banach-spaces/grothendieck-inequalities/christensen-sinclair-bounded-form.md)
- [Completely bounded linear maps](../matrix-norms-and-complete-boundedness/completely-bounded-map.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), equations (14.1)–(14.2), author p. 47.
- Gilles Pisier and Dimitri Shlyakhtenko, Grothendieck’s theorem for operator spaces, Inventiones Mathematicae 150 (2002), 185–217, DOI 10.1007/s00222-002-0235-x; arXiv:math/0108205v2 — [checked edition](https://arxiv.org/pdf/math/0108205v2), introduction equation (0.4), §1 discussion and Proposition 1.2.
