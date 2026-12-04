# The odd free-power coefficient Hopf algebra is exterior

For $B_*=\bigoplus_{m\ge0}\pi_*LP_m(\Sigma E)$, the product and addition-diagonal make B* a primitively generated exterior Hopf algebra over E*. Its odd primitive generators are the homology suspensions of the polynomial generators of A*. The decomposition and comparisons preserve weight.

## Proof sketch

Use the reduced bar of the augmented free algebra on E; free commutative algebra preserves the pushout defining its suspension, so weightwise bar realization identifies the target with LP_m(ΣE). In fixed weight m the reduced bar length is at most m, hence the bar spectral sequence has finite length. Its E2 is Tor over the polynomial A* and is exterior on homology-suspension classes. Those classes survive because their actual suspension maps detect them. Multiplicative generation makes every class permanent. Odd-square vanishing in the local commutative E-algebra removes exterior product extensions, and the finite-weight filtration compares bases. The suspension classes are primitive for the addition diagonal.

## Depends on

- [The even free-power coefficient Hopf algebra is polynomial](even-generator-free-power-polynomial-algebra.md)
- [The unital free E-algebra power functor](../localized-extended-powers/unital-free-e-algebra-power-functor.md)

## Proof depends on

- [Odd squares in K-local commutative E-algebras vanish](../localized-extended-powers/k-local-e-algebra-odd-squares-zero.md)
- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)

## Expansion

weightwise reduced-bar/free-algebra comparison and convergent multiplicative Tor spectral sequence: selected source route made explicit; root must admit actual bar and homology-suspension inputs, not reuse a merely module-relative two-sided bar without this commutative-algebra comparison.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proof of Proposition 7.2, p.358 (arXiv v2 proof of Proposition 7.3).
