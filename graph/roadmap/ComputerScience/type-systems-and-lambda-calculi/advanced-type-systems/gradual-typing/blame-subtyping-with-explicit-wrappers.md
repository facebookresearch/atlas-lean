# Blame-subtyping for $\lambda^{B\prime}$

Choose either variant of $\lambda^{B\prime}$ and any blame label $p$. If $M : \Gamma \vdash A$ is safe for $p$, then

$$\neg\bigl(M \longrightarrow^* \mathrm{blame}\,p\bigr).$$

The context $\Gamma$ need not be empty. The conclusion rules out only a finite reduction to the error with label $p$. It requires neither termination nor the absence of errors with any other label, the complement $\bar p$ included.

## Depends on

- [The ground-cast calculus $\lambda^{B\prime}$ with explicit wrappers](ground-casts-with-explicit-wrappers.md)
- [Safety for a blame label in $\lambda^{B\prime}$](safe-labels-in-the-ground-cast-calculus.md)

## Proof depends on

- [One step preserves blame safety in $\lambda^{B\prime}$](reduction-preserves-label-safety.md)

## Sources

- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §5.3.2, Corollary 58 (p. 39), instantiating §3.10, Theorem 16 (p. 23).
- Agda proof accompanying the paper (p. 4), v2.1: [ParamBlameSubtyping](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamBlameSubtyping.agda#L117-L188), `soundness-<:`, instantiated in [GroundInertXBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundInertXBlame.agda#L127-L133) and [GroundCastBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundCastBlame.agda#L150-L156).
