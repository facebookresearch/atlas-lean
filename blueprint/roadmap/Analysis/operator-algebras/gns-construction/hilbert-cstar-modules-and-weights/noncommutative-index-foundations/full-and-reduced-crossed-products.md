# Full and reduced crossed-product completions

Let \(G\) be a locally compact Hausdorff group, let \(\mu\) be a regular
left Haar measure, and let \(A\) be a possibly nonunital complex C-star
algebra. A point-norm continuous action
\(\alpha:G\to\operatorname{Aut}(A)\) acts on the compactly supported
continuous functions \(C_c(G,A)\) by twisted convolution and involution:
\[
 (f*g)(t)=\int_G f(s)\alpha_s(g(s^{-1}t))\,d\mu(s),
 \qquad
 f^*(t)=\Delta_G(t^{-1})\alpha_t(f(t^{-1})^*).
\]
The modular function belongs to the chosen left-Haar convention.

A covariant representation consists of a possibly degenerate star
representation \(\pi\) on a complex Hilbert space and a strongly continuous
unitary representation
\(U\) with \(U_g\pi(a)U_g^*=\pi(\alpha_g(a))\). Its integrated operator is
\[
 I_{\pi,U}(f)\xi=\int_G\pi(f(s))U_s\xi\,d\mu(s).
\]
It satisfies \(\|I_{\pi,U}(f)\|\leq\int_G\|f(s)\|\,d\mu(s)\).

The full crossed product is the C-star completion of this algebra in
\[
 \|f\|_u=\sup_{(\pi,U)}\|I_{\pi,U}(f)\|.
\]
The supremum, its C-star identity, and the passage through any null space
must be constructed. The collection of norm values and its independence
of representation universes must be justified.

For a faithful coefficient representation \(\pi_A:A\to B(H_A)\), the
regular covariant pair on \(L^2(G,\mu;H_A)\) has
\[
 (\Pi(a)\xi)(s)=\pi_A(\alpha_{s^{-1}}(a))\xi(s),
 \qquad (\lambda_g\xi)(s)=\xi(g^{-1}s)
\]
almost everywhere. The reduced crossed product is the operator-norm
closure of its integrated image. Independence of \(\pi_A\) and the
canonical quotient from the full completion are part of this definition.

For a nondiscrete group the canonical coefficient and group maps take
values in the multiplier algebra. The coefficient algebra is allowed to
be zero or nonseparable. No amenability hypothesis belongs to these two
constructions.

## Depends on

- [Point-norm C-star actions](../../../../not-yet-classified/point-norm-action/point-norm-cstar-action.md).
- [Covariant representations](../../../../not-yet-classified/covariant-representation/covariant-representation.md).
- [C-star tensor and completion foundations](cstar-tensor-products.md).
- [C-star seminorms](../../../../not-yet-classified/seminorm/cstar-seminorm.md).
- [Nonunital seminorm completion](../../../../not-yet-classified/seminorm-non-unital-completion/non-unital-completion.md).

## Proof depends on

- [Gelfand–Naimark representation](../../../c-star-algebra-gelfand-naimark.md).
- [Unitization inclusion](../../../../not-yet-classified/unitization/unitization-inclusion.md).

## Expansion

Keep the Haar twisted algebra, integrated operator laws and L1 bound
separate from completion, universality, and reduced-norm independence.
Construct the coefficient and group multiplier maps and their covariance.
The representation correspondence uses nondegenerate representations of
the completion and nondegenerate covariant pairs; the seminorm itself can
include degenerate pairs. Equality of full and reduced crossed products is
a further theorem with an amenability hypothesis.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
- Alain Connes, *Noncommutative Geometry*.
