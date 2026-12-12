# Constant-time programs as leakage noninterference

Let a small-step semantics be given as a labelled transition system on configurations, together with, for a program $p$, a set of *entry configurations*; a set of *complete endpoints*; at each configuration an optional *store*, which assigns every variable an array indexed by the natural numbers and is absent at an error configuration; and at each configuration an optional Boolean *guard value*. For the while programs over arrays of the source, the entry configurations have an ordinary store with $p$ still to execute, the complete endpoints are the configurations whose program is $\mathbf{skip}$, including the error configuration $\langle \bot, \mathbf{skip} \rangle$ reached by a failed assertion, and the guard value is the value of the condition of the $\mathbf{if}$ or $\mathbf{while}$ about to be evaluated.

A *branch-observing leakage model* $L$ assigns to each configuration $c$ a finite list $L(c)$ of observations, each either a Boolean or an observation of another kind (for example a memory index or an operand), such that the Booleans in $L(c)$, in order, are exactly the guard value of $c$: the single value $b$ when $c$ has guard value $b$, and none when $c$ has no guard value. The leakage of a finite run $c_0 c_1 \cdots c_m$ is the concatenation $L(c_0) L(c_1) \cdots L(c_m)$, which for $m = 0$ is $L(c_0)$.

For a set $X$ of variables, two configurations are *$X$-equivalent* when, for every $x \in X$ and every index $i \in \mathbb N$, they have the same optional cell value at $(x, i)$: the entry $s(x, i)$ of an ordinary store $s$, and no value at an error configuration. So two error configurations are $X$-equivalent for every $X$, and an error configuration is $X$-equivalent to one with an ordinary store exactly when $X = \emptyset$.

**Definition.** Fix a leakage model $L$, a set $X_i$ of public inputs and a set $X_o$ of publicly observable outputs. The program $p$ is *constant-time secure* when:

1. for every two finite runs $\alpha = \alpha_0 \cdots \alpha_m$ and $\beta = \beta_0 \cdots \beta_n$ of the transition system, of any lengths $m, n \ge 0$, that start at entry configurations of $p$ and end at complete endpoints, if $\alpha_0$ and $\beta_0$ are $X_i$-equivalent and $\alpha_m$ and $\beta_n$ are $X_o$-equivalent, then $L(\alpha_0) \cdots L(\alpha_m) = L(\beta_0) \cdots L(\beta_n)$; and
2. for every two infinite runs $\alpha_0 \alpha_1 \cdots$ and $\beta_0 \beta_1 \cdots$ of the transition system that start at entry configurations of $p$, if $\alpha_0$ and $\beta_0$ are $X_i$-equivalent, then $L(\alpha_j) = L(\beta_j)$ for every $j \ge 0$.

The definition takes the semantics, its entry configurations, complete endpoints and guard values as given, and assumes neither determinism nor termination.

## Remarks

The source's claims beyond the statement above. "Contrasting our definition with other information flow policies, we observe that constant-time security asks that every two complete executions starting with $X_i$-equivalent states and ending with $X_o$-equivalent final states must be indistinguishable, while termination-insensitive non-interference asks that every two complete executions starting with $X_i$-equivalent states must end with $X_o$-equivalent final states." (Section 3.)

## Sources

- J. B. Almeida, M. Barbosa, G. Barthe, F. Dupressoir and M. Emmi, "Verifying constant-time implementations", *USENIX Security 2016*, <https://www.usenix.org/system/files/conference/usenixsecurity16/sec16_paper_almeida.pdf>: Section 3 (Figures 5–6, leakage models, Example 1 and the operand-leakage example, $X$-equivalence, Definition 1 and the comparison with noninterference) and Appendix A, Sections A.2–A.3 (Definition 3, whose clause for infinite executions compares their concatenated leakage rather than the observations at each step).
