# Hitting probabilities and expected contributions in profile HMMs

In a profile HMM with transition probabilities, the probabilities of visiting the match, delete and insert states follow from one forward recursion, and the expected numbers of letters the states emit, the expected sequence length and the total width of the HMM logo follow from them.

**Setting.** Let $h$ be a [profile HMM](../../sequence-alignment/profile-hidden-markov-models/profile-hmm.md) over a finite alphabet with $L$ nodes whose transition weights are [transition probabilities](is-stochastic.md): insert states only at nodes $1, \dots, L-1$; at each node $k < L$, nonnegative weights out of each state (at node $0$ only the begin state $B$) that sum to $1$ over the next match, delete and insert state; weight $1$ from the match and delete states at node $L$ to the end state; and self-loops of probability $A(I_i, I_i) < 1$. For $L=0$ the begin state goes directly to the end state with weight $1$. This allows the transitions of the SAM-type architecture, including $D_i \to I_i$ and $I_i \to D_{i+1}$; the [Plan 7 restrictions](../../sequence-alignment/profile-hidden-markov-models/is-plan7.md) forbid those two. Write $A$ for the transition probabilities. A walk is the list of the [types](../../sequence-alignment/profile-hidden-markov-models/profile-state.md) of the states it visits after $B$, with [weight](walk-prob.md) the product of its transition weights and its exit weight. Write $h(s_i)$ for the [hitting weight](hit.md) of the state $s_i$, the total weight of the walks that visit it after $B$, and $c(s_i)$ for its [weighted contribution](contrib.md), the total over walks of the number of letters it emits along the walk times the walk's weight, where each visit to a match or insert state emits one letter and a delete state emits none.

**Theorem.**

- The weights of the walks are nonnegative and sum to $1$, so they are the law of a random walk. Under it, $h(s_i)$ is the probability of visiting $s_i$ after $B$, $c(s_i)$ is the expected number of letters $s_i$ emits, and the [weighted length](expected-length.md) is the expected number of letters.
- A walk of positive probability visits exactly one of $M_i$ and $D_i$ for each $1 \le i \le L$, and $h(D_i) = 1 - h(M_i)$.
- If $L \ge 1$, then $h(M_1) = A(B, M_1)$.
- For $1 \le i < L$,

$$
h(I_i) = h(M_i)\,A(M_i, I_i) + h(D_i)\,A(D_i, I_i), \qquad h(M_{i+1}) = h(M_i)\,A(M_i, M_{i+1}) + h(D_i)\,A(D_i, M_{i+1}) + h(I_i)\,\mu_{i+1},
$$

  where $\mu_{i+1} = A(I_i, M_{i+1}) / (1 - A(I_i, I_i))$.
- Under the Plan 7 restrictions, for $1 \le i < L$, $h(I_i) = h(M_i)\,A(M_i, I_i)$ and $h(M_{i+1}) = h(M_i)\,A(M_i, M_{i+1}) + h(D_i)\,A(D_i, M_{i+1}) + h(I_i)$.
- The [forward pass](hit-pass.md) returns the triples $(h(M_i), h(D_i), h(I_i))$ for $i = 1, \dots, L$, using $11L$ arithmetic operations.
- $c(M_i) = h(M_i)$ for $1 \le i \le L$.
- For $1 \le i < L$, a walk visiting $I_i$ emits there a geometric number of letters with exit probability $1 - A(I_i, I_i)$: the probability that $I_i$ emits $n + 1$ letters is $h(I_i)\,(1 - A(I_i, I_i))\,A(I_i, I_i)^n$. Moreover

$$
c(I_i) = \frac{h(I_i)}{1 - A(I_i, I_i)} \ge h(I_i).
$$

- The expected length of the emitted sequence is $\sum_{i=1}^{L} h(M_i) + \sum_{i=1}^{L-1} \dfrac{h(I_i)}{1 - A(I_i, I_i)}$.
- For every background distribution, the widths of the stacks of the [HMM logo](logo.md) sum to the expected length, and the part of each stack shaded for the hitting probability is no wider than the stack.

## Remarks

The source states its Propositions 1–3 for transition probabilities with $A_{s,t} \ge 0$ and $\sum_t A_{s,t} = 1$ (Background), without the bound $A_{I_i,I_i} < 1$, although its $\mu_i$ (Proposition 1) and its $c(I_i)$ (Proposition 2) divide by $1 - A_{I_{i-1},I_{i-1}}$ and $1 - A_{I_i,I_i}$. Without the bound they fail when an insert state is absorbing. For $L = 2$ in the Plan7 topology, with $A_{B,M_1} = 1$, $A_{M_1,M_2} = A_{M_1,I_1} = 1/2$ and $A_{I_1,I_1} = 1$, a path that enters $I_1$ never reaches $E$, so the only path $B \to \cdots \to E$ of positive probability is $B, M_1, M_2, E$, of probability $1/2$. Taking $h(s)$, as the source computes it, as the sum of the probabilities of the paths $B \to \cdots \to E$ that visit $s$, this gives $h(M_1) = 1/2 \ne A_{B,M_1}$ and $h(D_2) = 0 \ne 1 - h(M_2)$, and $\mu_2$ and $c(I_1)$ are $0/0$.

Here $A_{s,t}$ is the source's notation for $A(s, t)$, and $E$ is the end state.

## Sources

- B. Schuster-Böckler, J. Schultz, S. Rahmann, "HMM Logos for visualization of protein families", BMC Bioinformatics 5:7 (2004), Background (transition probabilities, Plan7 and SAM topologies, Figure 1), Results, "HMM Logo concepts" (Definitions 1–2 and Propositions 1–3) and "HMM Logo layout", <https://doi.org/10.1186/1471-2105-5-7>, PMCID PMC341448.
