# Maps from perfect objects into flat modules factor through finite free objects

Let $R$ be an associative unital ring spectrum and $N$ a right $R$-module with flat graded right coefficient module $\pi_*N$. Every right $R$-module map $f:C\to N$ from a perfect right module factors through a finite free right $R$-module $F$. The factorization includes a homotopy between $C\to F\to N$ and $f$.

## Proof sketch

Perfect duality and the right/left flat tensor formula identify $\pi_0\operatorname{Map}_R(C,N)$ with the degree-zero part of $\pi_*N\otimes_{\pi_*R}\pi_*D_RC$. Express $[f]$ as a finite sum $m_d\otimes\phi_{-d}$. The factor $\phi_{-d}$ represents $C\to\Sigma^dR$, followed by the map $\Sigma^dR\to N$ represented by $m_d$. Collect the finite family of shifts into $F$ and sum these maps. Their composite represents $[f]$, giving the required homotopy. No finite-generation condition on $N$ is used.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [finite free ring module spectrum](finite-free-ring-module-spectrum.md)
- [graded right module over associative algebra](../../../../../../Algebra/modules/graded-module-constructions/graded-right-module-over-associative-algebra.md)
- [graded right left balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-right-left-balanced-tensor.md)

## Proof depends on

- [perfect ring module duality](perfect-ring-module-duality.md)
- [perfect flat module kunneth](perfect-flat-module-kunneth.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1) implies (2), p.2073, after the coefficient isomorphism: finite homogeneous tensor factorization, in right-module order.
