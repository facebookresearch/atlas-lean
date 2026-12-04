# Expansion of a multiple zeta bracket

Writing k=(k_1,…,k_p), |k|=Σk_j and k!=product k_j!, the bracket equals, modulo a holomorphic remainder on any prescribed right half-plane, a sufficiently long finite sum of [ (−1)^|k| GammaEuler(z+p+|k|)/(k! product_(j=1)^p(k_1+⋯+k_j+j)) ] Tr(epsilon X_0 nabla^k_1(X_1)⋯nabla^k_p(X_p) Delta^(−z−p−|k|)).

## Proof sketch

Move every resolvent to the right with the commutator expansion. Cauchy’s formula produces the complex-power binomial coefficient; the gamma functional equation converts it to the displayed coefficient. The order of each remainder decreases with |k|, so sufficiently many terms make its trace holomorphic on the prescribed half-plane.

## Depends on

- [The multiple zeta bracket](multiple-zeta-bracket.md)

## Proof depends on

- [Expansion of differential commutators with a resolvent](resolvent-commutator-expansion.md)
- [A finite analytic dimension bound](../differential-calculus/finite-analytic-dimension.md)
- [The analytic-order threshold for trace class](../differential-calculus/low-analytic-order-trace-class.md)
- [Recurrence of the gamma function](../../../../../../special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Full proof of Proposition4.14, coefficient c(k) and asymptotic expansion, pp.97–99.
