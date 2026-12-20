# Binary linear circuits and gate complexity

Let $K$ be a field and $I$ and $O$ finite sets of inputs and outputs.

**Definition.** A *binary linear gate* over a set $W$ of wires forms $au+bv$ from two wires $u,v\in W$, possibly equal, with coefficients $a,b\in K$. A *readout* over $W$ is either zero or $cw$ for one wire $w\in W$ and a coefficient $c\in K$. A *circuit* with $k$ gates consists of gates $1,\dots,k$, where gate $\ell$ is a binary linear gate over the inputs and gates $1,\dots,\ell-1$, together with one readout for each output over the inputs and all $k$ gates. It *realizes* the $O\times I$ matrix whose column $i$ lists the outputs on the $i$-th standard basis input. The *gate complexity* $s(M)$ of $M\in K^{O\times I}$ is the least $k$ such that some circuit with $k$ gates realizes $M$.

Readouts cost nothing, so copying, permuting and scaling wires is free.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [binary linear gates, readouts, circuits, realization and gate complexity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L64-L127), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.
