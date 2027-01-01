# Tor by deriving the first tensor factor

Let $\mathcal C$ be an abelian monoidal category in which every object admits a projective resolution and tensoring is additive in each variable. For every integer $n\geq 0$, the bifunctor $\operatorname{Tor}'_n:\mathcal C\times\mathcal C\to\mathcal C$ is defined by

$$
\operatorname{Tor}'_n(X,Y)=L_n(-\otimes Y)(X).
$$

Here $L_n$ denotes the $n$th left derived functor. For fixed $Y$ it acts on morphisms in $X$ by this functor. A morphism $Y\to Y'$ acts by the derived natural transformation of tensor functors. In terms of a projective resolution $P_\bullet$ of $X$, the value is canonically isomorphic to $H_n(P_\bullet\otimes Y)$.

## Sources

- Mathlib, [`CategoryTheory.Tor'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Tor.lean#L36-L52) and [`CategoryTheory.ProjectiveResolution.isoLeftDerivedObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/LeftDerived.lean#L103-L115).
