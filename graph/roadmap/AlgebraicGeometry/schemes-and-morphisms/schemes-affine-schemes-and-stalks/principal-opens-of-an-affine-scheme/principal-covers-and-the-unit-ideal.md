# Principal opens cover the spectrum exactly when their elements generate the unit ideal

Let $R$ be a commutative semiring with identity, for example a commutative ring, and let $(f_i)_{i\in I}$ be a family of elements of $R$. For $f\in R$, let $D(f)$ be the principal open of $\operatorname{Spec}R$ given by $f$, the set of prime ideals of $R$ that do not contain $f$.

Then $\operatorname{Spec}R=\bigcup_{i\in I}D(f_i)$ if and only if the elements $f_i$ generate the unit ideal of $R$, that is, $1$ is a sum of finitely many products $r_if_i$ with $r_i\in R$.

The index set may be infinite or empty. When it is empty, the statement says that $\operatorname{Spec}R$ is empty exactly when $1=0$ in $R$.

## Sources

- Mathlib, [`PrimeSpectrum.iSup_basicOpen_eq_top_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L614-L615 "PrimeSpectrum.iSup_basicOpen_eq_top_iff").
