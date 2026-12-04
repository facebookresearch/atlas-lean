# Maps from perfect objects into flat modules factor through finite free objects

Let $R$ be a commutative ring spectrum and $N$ an $R$-module with $\pi_*N$ flat over $\pi_*R$. Every $R$-module map $f:C\to N$ from a perfect module factors through a finite free $R$-module $F$. The factorization includes a homotopy between the composite $C\to F\to N$ and $f$.

## Proof sketch

Perfect duality and the flat tensor formula identify $\pi_0\operatorname{Map}_R(C,N)$ with the degree-zero part of $\pi_*D_RC\otimes_{\pi_*R}\pi_*N$. Express $[f]$ as a finite sum of homogeneous elementary tensors. A factor in $\pi_{-d}D_RC$ represents $C\to\Sigma^dR$, and its matching factor in $\pi_dN$ represents $\Sigma^dR\to N$. Collect the finitely many shifts into $F$ and sum the maps. The composite represents $[f]$, giving the required homotopy. No finite-generation assumption on $N$ enters the argument.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [graded module balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-module-balanced-tensor.md)

## Proof depends on

- [perfect ring module duality](perfect-ring-module-duality.md)
- [perfect flat module kunneth](perfect-flat-module-kunneth.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1)⇒(2), p.2073, immediately after the coefficient-isomorphism claim.
