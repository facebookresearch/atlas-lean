# The factorial valuation recurrence used for block subgroups

For a prime p and integers a≥0,0≤b<p,

$$
\nu_p((pa+b)!)=a+\nu_p(a!).
$$

Consequently if m=Σ_i a_i p^i with0≤a_i<p, then

$$
\nu_p(m!)=\sum_i a_i\frac{p^i-1}{p-1}.
$$

Both formulas include m=0.

## Proof sketch

Factor the factorial into the multiples of p and the remaining factors. Exactly a multiples contribute one p each; dividing them by p leaves a!, and every remaining factor is prime to p. Thus the first recurrence holds. Iterating it on the base-p digits gives nu_p(m!)=Σ_(j≥1)floor(m/p^j). Substitute the finite digit expansion and sum each geometric series to obtain the second formula. All sums are finite; no analytic valuation or convergence assumption is involved.

## Depends on

- [Prime number](../../../../../../NumberTheory/primes-primality/prime-number.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proof of Proposition 3.9,p. 338 (arXiv v2 Proposition 3.17), the Sylow-order calculation expanded explicitly.
- The mathlib Community, mathlib4 atfc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean), multiplicity_factorial_mul,lines634–640; multiplicity_factorial_mul_add,lines655–663. They are global declarations in a section, not Nat-namespace declarations.
