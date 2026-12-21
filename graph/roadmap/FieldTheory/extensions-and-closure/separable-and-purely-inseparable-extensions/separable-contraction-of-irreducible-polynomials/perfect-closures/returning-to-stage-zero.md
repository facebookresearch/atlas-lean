# Iterated Frobenius recovers the initial-stage image

Let $R$ be a commutative ring with identity of prime characteristic $p$. Write $[n,a]$ for the class of $a\in R$ at stage $n\geq0$ of its perfect closure, formed by using $a\mapsto a^p$ from one stage to the next. Let $\iota:R\to R^{\mathrm{pf}}$ be the canonical ring homomorphism. For each $n\geq0$ and $a\in R$, applying the Frobenius of the perfect closure $n$ times to $[n,a]$ gives $\iota(a)$:

$$
 [n,a]^{p^n}=\iota(a).
$$

The power on the left is computed in the perfect closure, not in its $n$th input ring.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, the description after (4.7), p. 12, of applying Frobenius to a representative from a positive stage.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.iterate_frobenius_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L416 "PerfectClosure.iterate_frobenius_mk").
