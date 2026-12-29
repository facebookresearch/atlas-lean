# Reversibility of a Markov kernel implies invariance

Let $\mu$ be any measure on a measurable space $E$ and $K$ a Markov kernel
on $E$: each $K(x,\cdot)$ is a probability measure and $x\mapsto K(x,B)$
is measurable for every measurable $B\subseteq E$.
Suppose $K$ is reversible with respect to $\mu$, meaning that for all
measurable $A,B\subseteq E$,

$$
\int_A K(x,B)\,\mu(dx)=\int_B K(y,A)\,\mu(dy).
$$

Then $\mu$ is invariant under $K$: for every measurable $B\subseteq E$,

$$
\int_E K(x,B)\,\mu(dx)=\mu(B).
$$

The integrals take values in $[0,\infty]$; $\mu$ need not be finite.

## Sources

- Mathlib, [`ProbabilityTheory.Kernel.IsReversible.invariant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Invariance.lean#L61-L69), with [`IsReversible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Invariance.lean#L55-L59) and [`Invariant`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Invariance.lean#L36-L39).
