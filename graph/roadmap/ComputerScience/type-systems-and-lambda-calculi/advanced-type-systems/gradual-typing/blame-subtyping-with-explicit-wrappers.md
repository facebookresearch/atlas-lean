# Blame-subtyping for $\lambda^{B\prime}$

Choose either variant of $\lambda^{B\prime}$ and any blame label $p$. If $M : \Gamma \vdash A$ is safe for $p$, then

$$\neg\bigl(M \longrightarrow^* \mathrm{blame}\,p\bigr).$$

Here $\lambda^{B\prime}$ has the rules of release v2.1 described on the calculus page. The context $\Gamma$ need not be empty. The hypothesis constrains every cast and every blame error whose label has the number $n(p)$, of either sign. The conclusion is stated for the label $p$ and rules out only a finite reduction to $\mathrm{blame}\,p$; it does not assert termination.

## Depends on

- [The ground-cast calculus $\lambda^{B\prime}$ with explicit wrappers](ground-casts-with-explicit-wrappers.md)
- [Safety for a blame label in $\lambda^{B\prime}$](safe-labels-in-the-ground-cast-calculus.md)

## Proof depends on

- [One step preserves blame safety in $\lambda^{B\prime}$](reduction-preserves-label-safety.md)

## Sources

- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §5.3.2, Corollary 58 (p. 39), instantiating §3.10, Theorem 16 (p. 23). The article states this for its printed presentation, whose variant 2 rules for active product and sum casts differ from release v2.1 (see the Remarks on the calculus page).
- Agda proof accompanying the paper (p. 4), v2.1: [ParamBlameSubtyping](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamBlameSubtyping.agda#L117-L188), `soundness-<:`, the proof for the calculus stated here, instantiated in [GroundInertXBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundInertXBlame.agda#L127-L133) and [GroundCastBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundCastBlame.agda#L150-L156).
