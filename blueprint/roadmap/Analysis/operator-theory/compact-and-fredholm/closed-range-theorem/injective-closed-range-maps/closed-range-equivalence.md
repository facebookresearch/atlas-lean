# A closed-range injective map gives an equivalence onto its range

Let $K$ and $L$ be nontrivially normed fields with mutually inverse isometric ring homomorphisms $\sigma:K\to L$ and $\tau:L\to K$. Let $E$ and $F$ be Banach spaces over $K$ and $L$, respectively, and let $f:E\to F$ be a continuous $\sigma$-semilinear map. If $f$ is injective and its range is closed in $F$, its range corestriction is a continuous $\sigma$-semilinear equivalence $E\simeq\operatorname{ran}f$. Its forward map is $x\mapsto f(x)$ regarded as a point of $\operatorname{ran}f$, and its inverse is continuous and $\tau$-semilinear.

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ContinuousLinearMap.equivRange` and the forward and inverse identities](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean#L347-L378). The scalar, normed-space, and completeness scopes are at lines 28–30, 65, and 84.
