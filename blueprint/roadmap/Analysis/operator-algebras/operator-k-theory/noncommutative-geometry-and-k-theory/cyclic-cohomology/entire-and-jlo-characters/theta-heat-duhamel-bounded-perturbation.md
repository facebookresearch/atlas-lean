# Trace-norm heat Duhamel differentiation

Let D_s=D+sV with V bounded self-adjoint, compact resolvent D and all-times theta summability. For r>0, s↦e^(−rD_s²) is C^1 in trace norm and its derivative is −∫_0^r[e^(−uD_s²)D_sV e^(−(r−u)D_s²)+e^(−uD_s²)V D_s e^(−(r−u)D_s²)]du. The products are the bounded heat-smoothed extensions for 0<u<r.

## Proof sketch

Differentiate the interaction picture for e^(itD_s) on the common domain; bounded V gives operator-norm Duhamel differentiation. Apply the Gaussian Fourier formula for e^(−rD_s²). The scalar divided-difference identity (e^(−rx²)−e^(−ry²))/(x−y)=−(x+y)∫_0^r e^(−ux²)e^(−(r−u)y²)du gives the displayed heat formula by spectral approximation. Its trace norm is dominated by C_r||V||(u^−1/2+(r−u)^−1/2)Tr(e^(−rD_s²/2)), uniformly on compact s intervals. Trace-norm continuity follows by finite spectral projections of the fixed D: their heat tails in Hilbert–Schmidt norm are at most N^−1||D e^(−rD_s²/2)||_2, uniformly bounded using D=D_s−sV and a smaller positive heat time. Thus the Bochner integral and its derivative hold in S_1, rather than only in operator norm.

## Depends on

- [Theta summability under bounded self-adjoint perturbation](../../spectral-triples/summability-and-index-pairings/bounded-perturbation-theta-summability.md)

## Proof depends on

- [Arbitrary-Hilbert self-adjoint spectral resolution](../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/unbounded-self-adjoint-spectral-resolution.md)
- [Hölder multiplication for Schatten operators](../../../../../operator-theory/spectral-theory/schatten-holder-inequality.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../../../operator-theory/spectral-theory/trace-class-and-positive-trace/trace-class-ideal-and-cyclic-trace.md)

## Sources

- Bruce Blackadar, Operator Algebras: Theory of C*-Algebras and von Neumann Algebras, Springer, 2006 — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.4 spectral calculus and I.8.5.5–7 Hilbert–Schmidt/trace-norm completeness, pp.34–36,44–45.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV §8 heat construction, pp.400–401,416–417; explicit bounded-perturbation Fourier/Duhamel deduction.
