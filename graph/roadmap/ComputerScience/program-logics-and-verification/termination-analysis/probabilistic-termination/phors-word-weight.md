# Weight of a choice word in a probabilistic higher-order recursion scheme

Let $\mathcal{G}$ be a [probabilistic higher-order recursion scheme](phors-scheme.md),
$t$ an [applicative term](phors-terms.md) of ground type in any parameter context,
and $\pi$ a finite word over $\{L,R\}$. Starting at $t$, follow one
[head rewrite](phors-head-step.md) per letter, taking the left branch for $L$ and the right branch for $R$.

The rational weight $\mathcal{P}(\mathcal{G},t,\pi)$ is the product of the selected branch probabilities
if all letters are consumed and the resulting term is $\mathtt{e}$. It is zero otherwise,
including when a letter remains after termination or the head is blocked.
The empty word has weight $1$ at $\mathtt{e}$ and $0$ at every other term.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
