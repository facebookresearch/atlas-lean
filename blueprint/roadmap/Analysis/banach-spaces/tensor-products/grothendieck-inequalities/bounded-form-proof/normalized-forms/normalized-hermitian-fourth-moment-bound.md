# A fourth-moment estimate for the imaginary part

Under u(1,1)=||u||=1 with phi=u(·,1), psi=u(1,·), self-adjoint a∈A,b∈B satisfy |Im u(a,b)|≤2phi(a⁴)^(1/4)psi(b⁴)^(1/4).

## Proof sketch

Use the iterated bidual extension and spectral cuts e_t,f_s for a,b. The two available weak-star continuities justify integration first in one variable and then the other. Unit values are real, so replacing a cut by its complement changes the imaginary part only by sign. The projection estimate bounds it by the product of the two integrals of sqrt(phi(e_t)(1−phi(e_t))) and sqrt(psi(f_s)(1−psi(f_s))). For the scalar distribution F(t)=phi(e_t), split the integral at±T; Cauchy–Schwarz and integration by parts give at most T+phi(a⁴)^(1/2)/(2T). Its infimum is sqrt(2)phi(a⁴)^(1/4), including the zero-moment limit. Multiply the two bounds.

## Depends on

- [The real part of a normalized form on self-adjoint elements](normalized-hermitian-real-part-bound.md)

## Proof depends on

- [The imaginary part of a normalized form on projections](normalized-projection-imaginary-bound.md)
- [Norm-preserving iterated bidual extension of a bilinear form](../four-state-interpolation/iterated-bidual-bilinear-extension.md)
- [The bounded measurable spectral star representation](../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-borel-functional-calculus.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Lemma3.3 and its full spectral-tail calculation, printed pp.101–104.
