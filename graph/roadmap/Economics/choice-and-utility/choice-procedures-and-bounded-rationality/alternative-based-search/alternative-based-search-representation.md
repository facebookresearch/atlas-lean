# Characterization of alternative-based search

Let $X$ be a nonempty finite set and $\mathcal X$ the set of its nonempty subsets. A *choice process* assigns to each $A \in \mathcal X$ a sequence $C_A = (C_A(t))_{t \ge 1}$ of nonempty subsets of $A$ (the objects chosen after contemplating $A$ for $t$ periods). It has an *alternative-based search (ABS) representation* $(u, S)$ if there are $u : X \to \mathbb R$ and, for each $A \in \mathcal X$, a sequence $S_A = (S_A(t))_{t \ge 1}$ of nonempty subsets of $A$ with $S_A(t) \subseteq S_A(t+1)$ for all $t$, such that $C_A(t) = \arg\max_{x \in S_A(t)} u(x)$ for all $A$ and $t$. Define relations on $X$ by: $x \sim y$ if $\{x, y\} \subseteq C_A(t)$ for some $A \in \mathcal X$ and $t \ge 1$; and $x \succ_C y$ if there are $A \in \mathcal X$ and $s, t \ge 1$ with $y \in C_A(s)$, $x \in C_A(s+t)$ and $y \notin C_A(s+t)$. Relations $P$ and $I$ on $X$, with $I$ symmetric, satisfy *only weak cycles* if for every chain $x_1, \dots, x_n$ with $x_1 = x_n$ and $x_k \mathrel{(P \cup I)} x_{k+1}$ for all $k < n$, no $k$ has $x_k \mathrel{P} x_{k+1}$.

**Theorem.** A choice process has an ABS representation if and only if $\succ_C$ and $\sim$ satisfy only weak cycles.

## Depends on

None beyond the definitions on this page.

## Sources

- A. Caplin and M. Dean, "Search, choice, and revealed preference", *Theoretical Economics* 6 (2011), 19–48, <https://doi.org/10.3982/TE592>, Section 2.1 (Definition 1, choice processes), Section 2.2 (Definition 2, ABS representations; Definition 3, the relations $\sim$ and $\succ_C$; Lemma 1 and the only-weak-cycles condition; Theorem 1).
