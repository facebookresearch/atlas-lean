# Quotient lifting controlled by operator-space exactness

Let E be a finite-dimensional exact operator space, D a complex C*-algebra and J a
closed two-sided star ideal. The natural map (E⊗minD)/(E⊗minJ)→E⊗min(D/J) is an
isomorphism with inverse norm at most ex(E). Thus for t∈E⊙(D/J) and every epsilon>0
there is a lift t_tilde∈E⊙D with ||t_tilde||min≤(ex(E)+epsilon)||t||min; t=0 has the
zero lift.

## Proof sketch

Approximate E completely isomorphically by a subspace of a finite matrix algebra with
cost arbitrarily close to ex(E). Matrix-algebra tensor quotients lift isometrically;
transporting the quotient norm gives the stated inverse bound. Finite-dimensional
coefficient coordinates mean that elements of the completed E-tensor already have
algebraic representatives, so the lift remains algebraic.

## Depends on

- [Exactness of operator spaces](../matrix-norms-and-complete-boundedness/exactness-constant.md)
- [Minimal operator-space tensor product](minimal-tensor-product.md)
- [Operator-space quotients](operator-space-quotient.md)

## Proof depends on

- [Functoriality of the minimal operator-space tensor](minimal-tensor-functoriality.md)

## Sources

- Gilles Pisier and Dimitri Shlyakhtenko, Grothendieck’s theorem for operator spaces, Inventiones Mathematicae 150 (2002), 185–217, DOI 10.1007/s00222-002-0235-x; arXiv:math/0108205v2 — [checked edition](https://arxiv.org/pdf/math/0108205v2), §1.9, exact finite-dimensional quotient isomorphism and algebraic lifting, author p.16.
