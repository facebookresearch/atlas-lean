# Regularity and finite summability after canonical repair

The forced-unitized represented triple $(U,H\oplus H,D_K)$ is regular and finitely summable. Every original summability exponent $p>0$ remains valid: $\operatorname{Tr}((1+D^2)^{-p/2})<\infty$ implies $\operatorname{Tr}((1+D_K^2)^{-p/2})<\infty$.

## Proof sketch

Here $|D_K|=\operatorname{diag}(|D|+K,|D|+K)$. The derivations $\operatorname{ad}|D|$ and $\operatorname{ad}K$ commute because $|D|K=K|D|=0$. Expand each iterated repaired commutator binomially: the term without $K$ is an original regular operator, and every term containing $K$ is smooth finite rank. The off-diagonal coefficients in $[D_K,\rho^+(a)]$ have the same property. Domain preservation holds at every stage since all smooth finite-rank operators preserve the power domains. Finite summability follows from the two-copy square: its inverse power differs from two copies of the original inverse power only on the finite kernel, where the scalar weight changes from one to $2^{-p/2}$.

## Depends on

- [Residue data with a canonical finite kernel](noninvertible-residue-datum.md)
- [The forced unitized two-copy representation](unitized-two-copy-representation.md)
- [The canonical two-copy kernel operator](canonical-kernel-operator.md)

## Proof depends on

- [The bounded commutator of the repaired representation](kernel-representation-commutator.md)
- [The two-sided smooth finite-rank star ideal](smooth-finite-rank-star-ideal.md)
- [The domain and square of the kernel path](kernel-operator-square-domain.md)
- [Regular operators preserve every power domain](../differential-calculus/regular-operators-preserve-smooth-domain.md)
- [Self-adjointness of real measurable spectral integrals](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/unbounded-real-borel-calculus.md)
- [Schatten ideals and their norm conventions](../../../../../../operator-theory/spectral-theory/schatten-operator-ideals.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Sections 4.5 and 6.1, pp.99–102,106–107; the canonical kernel and power-domain calculations are explicit specializations.
