# The monad structure on algebraic power approximation

The direct-sum functor T has unit η:I→T and multiplication μ:TT→T compatible with the unit and substitution of LP. For each M, αη equals π*j and αμ equals the composite $TT(\pi_*M)\xrightarrow{T\alpha}T(\pi_*LP M)\xrightarrow{\alpha}\pi_*LPLP M\to\pi_*LP M$.

## Proof sketch

On finite-free F, each localized weight LP_b(F) is finite free. To build multiplication on T_a(T(π*F)), first take a finite set of weights J and realize their coefficient sum by the finite-free wedge F_J=⋁_(b∈J)LP_b(F). The finite-free weight approximation identifies T_a(π*F_J) with π*LP_a(F_J). The maps of each chosen weight into LP(F), followed by its genuine block-substitution multiplication, define the comparison. The binomial decomposition retains the separate weights b_1,…,b_a of the blocks, whose output has weight b_1+⋯+b_a; the special uniform case is T_aT_b→T_ab. Only finitely many output weights occur for each J and a, so this lands in the uncompleted direct-sum T(π*F). Filtered-colimit preservation passes from finite J to all weights; finite-free Kan density and its presentations extend the structure to arbitrary modules. Unit and associativity are checked on these finite block diagrams using the LP monad identities and then extended by uniqueness. This retains mixed weights rather than constructing multiplication solely from uniform block sizes.

## Depends on

- [The weight-m algebraic approximation functor](morava-weight-approximation-functor.md)
- [The natural map from algebraic to spectral weight-m powers](weight-approximation-natural-map.md)
- [Localized extended powers and their monad](../localized-extended-powers/localized-extended-power-monad.md)

## Proof depends on

- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [The weight functor is the Kan extension of its finite-free restriction](weight-approximation-finite-free-density.md)
- [The weight approximation preserves filtered colimits and reflexive coequalizers](weight-approximation-sifted-colimits.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 4.5 and proof, p. 344 (arXiv v2 Proposition 4.10).
