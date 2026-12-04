# The repaired calculus preserves analytic dimension and poles

The filtered involutive algebra $\mathcal E$ is a generalized differential algebra of order two for $\Delta_K$, with the same finite analytic dimension bound $d$. It contains $I,D_K,\rho^+(U)$ and $[D_K,\rho^+(U)]$ in their required orders, and $\Gamma_K$ in order zero in even data. For $Y\in\mathcal E_q$, the trace of $Y|D_K|^{-z}$ continues meromorphically with poles in the same $F+q$. If the original selected data have only simple poles, so do these traces.

## Proof sketch

The smooth finite-rank ideal makes products, formal adjoints and the commutator correction $[K,X]$ stay in the required filtration. The basic estimate transfers through the equivalent graph norms; smooth finite-rank terms satisfy it at every output level. Every matrix entry is trace class in the initial half-plane, so the matrix operator is trace class; its trace is the sum of its diagonal traces. Since $L^{-z/2}=|D|^{-z}(1-K)+K$, an old coefficient changes its zeta trace only by the constant finite-rank term $\operatorname{Tr}(XK)$. The added smooth terms have entire traces. Thus trace-class bounds, continuation and pole multiplicities are preserved, including grading weights, because the original grading preserves the filtration.

## Depends on

- [The matrix calculus with smooth finite-rank coefficients](repaired-differential-calculus.md)
- [The forced unitized two-copy representation](unitized-two-copy-representation.md)

## Proof depends on

- [The two-sided smooth finite-rank star ideal](smooth-finite-rank-star-ideal.md)
- [Entire traces of smooth finite-rank coefficients](smooth-finite-rank-zeta-entire.md)
- [The bounded commutator of the repaired representation](kernel-representation-commutator.md)
- [Self-adjointness and invertibility of the canonical repair](kernel-operator-invertibility-and-grading.md)
- [Differential operators act on the full nonnegative Hilbert scale](../differential-calculus/differential-sobolev-scale-estimate.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Section 6.1, Lemma 6.3 and its trace-class/entire-difference proof, p.107; the canonical projection case gives the displayed direct decomposition.
