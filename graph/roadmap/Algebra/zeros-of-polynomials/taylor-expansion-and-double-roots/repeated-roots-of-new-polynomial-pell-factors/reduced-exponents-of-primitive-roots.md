# Reduced exponents of complex primitive roots

For $z\in\mathbb C$ and a positive integer $m$, the multiplicative order of $z$ is $m$ if and only if there exists an integer $r$ with $0\le r<m$ and $\gcd(r,m)=1$ such that

$$
z=\exp(2\pi i r/m).
$$

## Sources

- Mathlib, [`Complex.isPrimitiveRoot_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/Complex.lean#L96-L97 "Complex.isPrimitiveRoot_iff"). For the conventions in the statement: [`IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63-L65 "IsPrimitiveRoot").
