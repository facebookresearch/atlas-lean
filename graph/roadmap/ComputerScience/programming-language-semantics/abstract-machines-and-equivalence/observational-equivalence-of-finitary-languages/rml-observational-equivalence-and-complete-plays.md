# Complete plays characterize observational equivalence in Reduced ML

Let $\Gamma \vdash M : \theta$ and $\Gamma \vdash N : \theta$ be well-typed terms in finitary Reduced ML (RML), the call-by-value language with function types and the base types $\mathsf{unit}$, finite $\mathsf{int}$ and $\mathsf{intref}$. Write $M \simeq_{\mathrm{obs}} N$ if, for every RML context $C[-]$ that closes both terms and yields terms of type $\mathsf{unit}$, $C[M]$ terminates exactly when $C[N]$ does.

Let $\sigma_M$ and $\sigma_N$ be the strategies interpreting these terms in the call-by-value game model, on the common prearena for $\Gamma \vdash \theta$. A play is a sequence of moves with justification pointers satisfying alternation, well-bracketing and visibility. A play is complete if each question has been answered; a complete play need not be maximal. For a strategy $\sigma$, write $\operatorname{comp}(\sigma)$ for its set of complete plays, with their pointers retained.

Then

$$
M \simeq_{\mathrm{obs}} N \quad\Longleftrightarrow\quad \operatorname{comp}(\sigma_M)=\operatorname{comp}(\sigma_N).
$$

## Depends on

- [Simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus-semantics-typing-normalization/simply-typed-lambda-calculus/ty.md)

## Proof depends on

None.

## Expansion

The missing prerequisites are a typed syntax and termination relation for RML, the legal plays on the model's prearenas, and the interpretation of RML terms by strategies on those prearenas.

## Sources

- Conrad Cotton-Barratt, David Hopkins, Andrzej S. Murawski and C.-H. Luke Ong, *Fragments of ML Decidable by Nested Data Class Memory Automata*, FoSSaCS 2015, pp. 249–263; arXiv:1501.04511v1, §2, “RML” and “Game Semantics”, Theorem 1 (attributed there to Abramsky and McCusker), read 22 December 2026.
