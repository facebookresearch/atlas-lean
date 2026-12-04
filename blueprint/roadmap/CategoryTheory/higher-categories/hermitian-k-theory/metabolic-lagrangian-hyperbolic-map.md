# The metabolic-to-hyperbolic Lagrangian functor

Define lag:Met(C,Q)→Hyp(C) by lag(w→x)=(w,D cof(w→x))=(w,fib(Dx→Dw)). Its hermitian refinement is fib(Qx→Qw)→fib(B_Q(x,w)→B_Q(w,w))≅B_Q(cof(w→x),w), identified with the hyperbolic pairing by the duality and symmetry.

## Construction

Polarize the form on x and pull back along w. The specified nullhomotopy over Qw gives the fiber lift. This defines the actual quadratic refinement of the exact arrow functor; the displayed duality formulas verify the Poincare condition.

## Depends on

- [Hyperbolic Poincare categories](hyperbolic-poincare-category.md)
- [Metabolic Poincare categories](metabolic-poincare-category.md)
- [Duality-preserving hermitian functors](duality-and-forms/duality-preserving-hermitian-functor.md)

## Proof depends on

- [A quadratic functor on an exact sequence](quadratic-structures/quadratic-functor-exact-sequence-square.md)
- [Exact-sequence projections and arrow rotation](quadratic-proof-inputs/stable-exact-sequence-arrow-projections.md)

## Sources

- B. Calmes et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica, DOI10.1007/s00029-022-00758-2 — [source edition](https://arxiv.org/abs/2009.07223), Construction2.3.8,explicit lag formula and hermitian refinement,printed37.
- B. Calmes et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica235(2025), DOI10.4310/acta.2025.n235.n2.a1 — [source edition](https://arxiv.org/abs/2009.07224v5), §3.1,lag is the restriction of p_hyp.
