# Finality of the direct sum on finite-free comma categories

Write \(D(N)\) for the ordinary category of finite-free \(E\)-modules \(F\) with
a graded coefficient map \(f:\pi_*F\to N\); arrows are homotopy-category maps of
\(E\)-modules commuting with these maps. For a positive finite family \((N_i)\),
the wedge and direct-sum maps give a final functor
\(\rho:\prod_i D(N_i)\to D(\bigoplus_i N_i)\).

## Proof sketch

A left adjoint sends \((F,f)\) to the tuple \((F,\operatorname{pr}_i f)_i\).
A map from \((F,f)\) to \(\rho((F_i,f_i)_i)\) is determined by its components
\(h_i:F\to F_i\) because the finite wedge is also a product. The condition on its
coefficients is exactly \(f_i\pi_*h_i=\operatorname{pr}_i f\) for each \(i\). This is
the adjunction's natural Hom-bijection. For each \((F,f)\) the corresponding unit
is initial in \((F,f)\downarrow\rho\), proving finality.

## Depends on

- [Finite-free module homotopy is an equivalence](../module-completion-and-freeness/finite-free-module-homotopy-equivalence.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, proof of Proposition 4.7, pp. 345–346 (arXiv v2 §4.14).
