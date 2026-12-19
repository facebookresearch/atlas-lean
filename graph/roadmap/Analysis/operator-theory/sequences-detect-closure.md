# Detecting closure by sequences in a Fréchet–Urysohn space

Let $X$ be a Fréchet–Urysohn space, so the closure of each subset is contained in its sequential closure. For $S\subseteq X$ and $x\in X$,

$$
x\in\overline S\quad\Longleftrightarrow\quad
\text{there is a sequence }(x_n)_{n\in\mathbb N}\text{ in }S\text{ with }x_n\to x.
$$

Sequential closure means the set of all limits of sequences in the given subset. No separation assumption is imposed.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`mem_closure_iff_seq_limit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sequences.lean#L106-L111).
