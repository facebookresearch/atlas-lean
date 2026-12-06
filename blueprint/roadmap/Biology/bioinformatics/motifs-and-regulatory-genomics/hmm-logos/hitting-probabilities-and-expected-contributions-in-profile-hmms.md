# Hitting probabilities and expected contributions in profile HMMs

**Setting.** A profile HMM of length $L$ has match states $M_i$ and silent delete states $D_i$ for $i = 1,\dots,L$, insert states $I_i$ for $i = 1,\dots,L-1$, a begin state $B$ and an end state $E$, with transition probabilities $A_{s,t} \ge 0$, $\sum_t A_{s,t} = 1$ for every state $s$, and $A_{s,t} = 0$ for every transition $s \to t$ the topology does not allow. In the Plan7 topology (as in HMMER), the allowed transitions from each position are $M_i \to I_i, M_{i+1}, D_{i+1}$; $D_i \to M_{i+1}, D_{i+1}$; and $I_i \to M_{i+1}$ together with the self-loop $I_i \to I_i$. The SAM-type topology (as in SAM) also allows $D_i \to I_i$ and $I_i \to D_{i+1}$. Assume that $A_{I_i,I_i} < 1$ for $i = 1,\dots,L-1$. The **hitting probability** $h(s)$ of a state is the probability that a random path $B \to \cdots \to E$ visits $s$. The **contribution** $C(s)$ of an emitting state is the number of letters it emits along the path, with expectation $c(s) = E[C(s)]$.

**Proposition (hitting probabilities).** Every path passes through exactly one of $M_i, D_i$, so $h(D_i) = 1 - h(M_i)$. Let $\mu_{i+1} = A_{I_i,M_{i+1}} / (1 - A_{I_i,I_i})$, the probability that a path leaving $I_i$ exits into $M_{i+1}$ rather than $D_{i+1}$, which is $1$ for the Plan7 topology. Then, starting from $h(M_1) = A_{B,M_1}$, for $i = 1,\dots,L-1$

$$h(I_i) = h(M_i)\,A_{M_i, I_i} + h(D_i)\,A_{D_i, I_i}, \qquad h(M_{i+1}) = h(M_i)\,A_{M_i,M_{i+1}} + h(D_i)\,A_{D_i,M_{i+1}} + h(I_i)\,\mu_{i+1},$$

which for the Plan7 topology read $h(I_i) = h(M_i)\,A_{M_i, I_i}$ and $h(M_{i+1}) = h(M_i)\,A_{M_i,M_{i+1}} + h(D_i)\,A_{D_i,M_{i+1}} + h(I_i)$. All hitting probabilities follow by one forward pass in $O(L)$ time despite the infinitely many paths created by insert self-loops.

**Proposition (expected contributions).** $c(M_i) = h(M_i)$, and since a visit to $I_i$ emits a geometric number of letters with exit probability $1 - A_{I_i,I_i}$,

$$c(I_i) = \frac{h(I_i)}{1 - A_{I_i, I_i}} \ge h(I_i).$$

By linearity of expectation, the expected length of an emitted sequence is $\sum_{i=1}^{L} h(M_i) + \sum_{i=1}^{L-1} \dfrac{h(I_i)}{1 - A_{I_i,I_i}}$.

**HMM logo.** Each emitting state receives a letter stack whose width is $c(s)$, so total logo width equals the expected sequence length, with insert stacks shaded to separate $h(s)$ from $c(s) - h(s)$; stack height is the information content of the state's emission distribution relative to the background, and letter heights are proportional to emission probabilities.

## Remarks

The source states its Propositions 1–3 for transition probabilities with $A_{s,t} \ge 0$ and $\sum_t A_{s,t} = 1$ (Background), without the bound $A_{I_i,I_i} < 1$, although its $\mu_i$ (Proposition 1) and its $c(I_i)$ (Proposition 2) divide by $1 - A_{I_{i-1},I_{i-1}}$ and $1 - A_{I_i,I_i}$. Without the bound they fail when an insert state is absorbing. For $L = 2$ in the Plan7 topology, with $A_{B,M_1} = 1$, $A_{M_1,M_2} = A_{M_1,I_1} = 1/2$ and $A_{I_1,I_1} = 1$, a path that enters $I_1$ never reaches $E$, so the only path $B \to \cdots \to E$ of positive probability is $B, M_1, M_2, E$, of probability $1/2$. Taking $h(s)$, as the source computes it, as the sum of the probabilities of the paths $B \to \cdots \to E$ that visit $s$, this gives $h(M_1) = 1/2 \ne A_{B,M_1}$ and $h(D_2) = 0 \ne 1 - h(M_2)$, and $\mu_2$ and $c(I_1)$ are $0/0$.

## Depends on

- [Profile hidden Markov model](../../sequence-alignment/profile-hidden-markov-models/profile-hmm.md)
- [Information content of a position weight matrix column](../position-weight-matrices/info-content.md)

## Expansion

There are three ways into $M_{i+1}$ (from $M_i$, from $D_i$, and from $I_i$, which a path leaves for $M_{i+1}$ with probability $\mu_{i+1}$, always in Plan7), and two ways into $I_i$ (from $M_i$ and, in the SAM-type topology, from $D_i$), which gives the recursion; self-loops change how long a path stays in $I_i$ but, as $A_{I_i,I_i} < 1$, not whether it leaves. Widths make positions that are often deleted visibly narrow and long insertions visibly wide, information that an ordinary sequence logo of the match emissions discards. Comparing logos of homologous subfamilies (Rab versus Ras GTPases) highlights positions where conservation or insertion behaviour differs.

## Sources

- B. Schuster-Böckler, J. Schultz, S. Rahmann, "HMM Logos for visualization of protein families", BMC Bioinformatics 5:7 (2004), Background (transition probabilities, Plan7 and SAM topologies, Figure 1), Results, "HMM Logo concepts" (Definitions 1–2 and Propositions 1–3) and "HMM Logo layout", <https://doi.org/10.1186/1471-2105-5-7>, PMCID PMC341448.
