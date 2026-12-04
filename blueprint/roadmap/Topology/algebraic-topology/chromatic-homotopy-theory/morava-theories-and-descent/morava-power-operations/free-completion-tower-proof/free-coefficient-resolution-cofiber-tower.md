# A free coefficient resolution is realized by an exact cofiber tower

Let E be a commutative S-algebra, M an E-module, and 0→P_d→...→P_0→π_*M→0 a chosen finite-length free graded coefficient resolution. Put C_0=π_*M and C_(s+1)=ker(P_s→C_s). There are E-modules Y_s, K_s with Y_0=M, K_s a free suspension module with π_*K_s=Σ^sP_s, and cofiber sequences K_s→Y_s→Y_(s+1)→ΣK_s. They satisfy π_*Y_s=Σ^sC_s, the first map induces the chosen surjection, the middle map induces zero, the boundary induces Σ^(s+1)(C_(s+1)→P_s), and Y_(d+1)=0.

## Proof sketch

Choose maps from the free-sphere generators of K_s into Y_s representing the surjection Σ^sP_s→Σ^sC_s. Define Y_(s+1) to be their cofiber. The coefficient long exact sequence and surjectivity identify its homotopy with the suspended kernel, and identify the boundary inclusion. Induct on s. The last algebraic kernel is zero, so the final cofiber has zero homotopy and is zero. This is exactly the published EKMM realization of a coefficient resolution; unrestricted homogeneous basis cardinalities are allowed.

## Depends on

- [homotopy free morava e module](homotopy-free-morava-e-module.md)
- [ekmm r module category](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-r-module-category.md)

## Proof depends on

- [free suspension module homotopy basis](../../../../stable-homotopy-theory/ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/free-suspension-module-homotopy-basis.md)

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Mathematical Surveys and Monographs47(1997). — [checked edition](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), IV§5, equations5.1–5.2 and properties(i)–(v), p.83.
