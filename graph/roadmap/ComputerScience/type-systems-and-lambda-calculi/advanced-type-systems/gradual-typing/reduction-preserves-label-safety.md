# One step preserves blame safety in $\lambda^{B\prime}$

In either variant of $\lambda^{B\prime}$, let $M,N : \Gamma \vdash A$ be terms in the same context at the same type. For any label $p$, if $M$ is safe for $p$ and $M\longrightarrow N$, then $N$ is safe for $p$.

## Depends on

- [The ground-cast calculus $\lambda^{B\prime}$ with explicit wrappers](ground-casts-with-explicit-wrappers.md)
- [Safety for a blame label in $\lambda^{B\prime}$](safe-labels-in-the-ground-cast-calculus.md)

## Proof depends on

- [Blame safety of the cast operations in $\lambda^{B\prime}$](blame-safety-of-ground-cast-operations.md)

## Sources

- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §3.10, Lemma 15 (p. 23), for the two instances of §5.3.2, Proposition 57 (p. 39). The article states this for its printed presentation, whose variant 2 rules for active product and sum casts differ from release v2.1 (see the Remarks on the calculus page).
- Agda proof accompanying the paper (p. 4), v2.1: [ParamBlameSubtyping](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamBlameSubtyping.agda#L31-L96), `preserve-allsafe` and its frame cases (the wrapper frame included), the proof for the calculus stated here, with `css` from [GroundInertXBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundInertXBlame.agda#L127-L133) or [GroundCastBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundCastBlame.agda#L150-L156).
