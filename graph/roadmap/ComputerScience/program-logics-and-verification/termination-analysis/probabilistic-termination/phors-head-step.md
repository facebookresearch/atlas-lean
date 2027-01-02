# Head rewriting in a probabilistic higher-order recursion scheme

Fix a [probabilistic higher-order recursion scheme](phors-scheme.md) $\mathcal{G}$.
A head step inspects an [applicative term](phors-terms.md) of ground type in any parameter context,
including the empty context. It does not evaluate arguments.

- The constant $\mathtt{e}$ signals successful termination.
- The constant $\Omega$ or a term headed by a parameter variable is blocked.
- For a non-terminal $F$ with [rule](phors-rule.md) $F\,x_1\cdots x_k = t_L \oplus_p t_R$,
  the term $F\,u_1\cdots u_k$ has two labelled successors. Write $\sigma$ for simultaneous
  substitution of $u_i$ for $x_i$ for $1\le i\le k$, leaving non-terminals unchanged.
  The left successor is $\sigma(t_L)$ with probability $p$ and the right successor is
  $\sigma(t_R)$ with probability $1-p$.

The two labels remain distinct even if the successors coincide or one probability is zero.
For a nullary rule the substitution is empty.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
