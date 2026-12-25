# Sliding-filament model of sarcomere shortening

This node covers the sliding-filament model of contraction in striated (skeletal) muscle, an empirical structural
account rather than a mathematical result. When a fiber is stimulated and Ca²⁺ bound to troponin exposes the
myosin-binding sites on actin, myosin heads of the thick filaments form cross-bridges with the thin (actin) filaments
and, using ATP, pull them toward the center of the sarcomere. The thin filaments slide past the thick filaments: the Z
lines move closer together and the I band narrows, while the A band, the extent of the thick filaments, keeps its width.
It is the sarcomere that shortens, not the filaments, and a fiber shortens as its sarcomeres, arranged in series along
its myofibrils, shorten.

## Depends on

- [Partition of an interval](../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md): the ordered Z-line positions in the geometric model of a chain.
- [Finite sum](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md): the sum of the individual sarcomere length changes.

## Proof depends on

- [Additivity of subinterval lengths](../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/sum-sub-eq.md): the total length between the outermost Z lines.
- [Telescoping of successive differences](../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/telescope-sum-of-embedding.md): the difference of the endpoint displacements, with no ordering assumption on the displacements.

## Expansion

A good expansion turns the account into a geometric model of one sarcomere: thick filaments of fixed length $a$ centered
in a sarcomere of length $s$, and thin filaments of fixed length $b$ attached to each Z line, with the A band of width
$a$, the I band of width $s - a$ and the overlap zone given by these lengths over the range of $s$ the model allows. Its
pages would define those band widths and state that a change $\Delta s$ in sarcomere length changes the I band by
$\Delta s$ and leaves the A band unchanged, and that the length of a chain of sarcomeres in series changes by the sum of
their changes. The filament lengths and admissible range of $s$ come from the cited source; the model asserts nothing
about cross-bridge kinetics.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 10.3, Muscle Fiber Contraction and Relaxation, "The Sliding Filament Model of Contraction" (thin filaments pulled past thick filaments; Z lines closer, I band smaller, A band unchanged; Ca²⁺, troponin and ATP requirements), <https://openstax.org/books/anatomy-and-physiology-2e/pages/10-3-muscle-fiber-contraction-and-relaxation>.
