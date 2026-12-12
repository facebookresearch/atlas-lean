# Maps to a semisimple module kill the source module radical

Let $R$ and $S$ be unital rings, let $\tau:R\to S$ be a **surjective** unital ring homomorphism, let $M$ be a left $R$-module, and let $N$ be a semisimple left $S$-module (each of its submodules has a complement). If $f:M\to N$ is additive and $f(rx)=\tau(r)f(x)$ for $r\in R$ and $x\in M$, then

$$\operatorname{rad}_R(M)\subseteq\ker f.$$

Here the radical is the intersection of the maximal proper $R$-submodules of $M$. It is the scalar map $\tau$ that must be surjective; $f$ need not be surjective and $M$ need not be semisimple.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemisimpleModule.jacobson_le_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L42 "IsSemisimpleModule.jacobson_le_ker").
