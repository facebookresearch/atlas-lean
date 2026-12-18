# Zwanzig-Szabo-Bagchi theorem: a small energetic bias toward native local conformations reduces protein folding time from astronomical to seconds

A protein that searched its conformations at random would need astronomically long to fold, but a small energetic bias favouring native local conformations makes the mean folding time grow only like a modest base to the power of the chain length.

Let a chain have $N$ residues, each either correct or incorrect; an incorrect residue becomes correct at rate $k_0>0$ and a correct one becomes incorrect at rate $k_1=Kk_0$, independently, where $K=(\nu-1)e^{-U/(k_BT)}$, $\nu\ge2$ is the number of local conformations per residue and $U\ge0$ the energy bias favouring the correct one. The number $m$ of incorrect residues is a birth-death chain on $\{0,\dots,N\}$ with rates $m\to m-1$ at $mk_0$ and $m\to m+1$ at $(N-m)Kk_0$; let $\tau_N$ be the mean first passage time to $m=0$ from the equilibrium distribution.

**Theorem (Zwanzig, Szabo and Bagchi, 1992).** Under the hypotheses above, as $N\to\infty$ with $K>0$ fixed:

$$
\tau_N=\frac{(1+K)^{N}}{N\,K\,k_0}\,\bigl(1+o(1)\bigr).
$$

Without bias ($U=0$) the base $1+K=\nu$ gives Levinthal's astronomical time; with a bias of a few $k_BT$, $K$ is small, $(1+K)^N$ is moderate for $N\approx100$, and folding times of seconds result.

## Depends on

None.

## Proof depends on

- [Moments of first-passage times as spanning-forest ratios](../../../../Biology/systems-biology/stochastic-reaction-networks/first-passage-times-in-the-linear-framework/moments-of-first-passage-times-as-spanning-forest-ratios.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state per-residue Markov model and reduction to a birth-death chain.
2. Equilibrium binomial law and the probability $(1+K)^{-N}$ of the native state.
3. Exact mean first passage time formula and its large-$N$ asymptotics (recurrence time of a rare state).
4. Comparison of biased and unbiased searches.

## Sources

- [R. Zwanzig, A. Szabo and B. Bagchi, *Levinthal's paradox*, Proceedings of the National Academy of Sciences USA 89(1) (1992), 20-22.](https://doi.org/10.1073/pnas.89.1.20)
