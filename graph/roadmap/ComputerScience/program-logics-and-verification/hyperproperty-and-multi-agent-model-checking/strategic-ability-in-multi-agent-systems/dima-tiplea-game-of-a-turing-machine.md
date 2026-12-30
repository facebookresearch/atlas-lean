# The Dima–Ţiplea game of a Turing machine

Let $M=(Q,\Sigma,q_0,B,\delta)$ be a deterministic Turing machine: a finite set $Q$ of states with initial state $q_0$, a finite tape alphabet $\Sigma$ containing the blank $B$, and a partial transition function $\delta:Q\times\Sigma\rightharpoonup Q\times\Sigma\times\{L,R\}$, where $\delta(q,a)=(q',a',X)$ means that in state $q$, reading $a$, the machine writes $a'$, enters $q'$ and moves its head one cell to the left if $X=L$ and to the right if $X=R$. The machine *halts* on its blank tape when its run from the initial configuration, in state $q_0$ with the head on the first cell of a blank tape, reaches a state $q$ and a scanned symbol $a$ for which $\delta(q,a)$ is undefined, or makes a move to the left at the first cell of the tape. Let $T_M$ be the set of the triples $(q,q',X)\in Q\times Q\times\{L,R\}$ such that $\delta(q,a)=(q',a',X)$ for some $a,a'\in\Sigma$.

The *Dima–Ţiplea game* $\mathcal G_M$ of $M$ is the following finite [concurrent game with imperfect information](model-templates-for-computational-strategies.md), with players $1$, $2$ and $3$ and initial state $s_{\mathrm{init}}$.

- **States.** $s_{\mathrm{init}}$, $s'_{\mathrm{init}}$, $s_{\mathrm{lb}}$, $s'_{\mathrm{lb}}$, $s_{\mathrm{gen}}$, $s_{\mathrm{tr}}$ and $s'_{\mathrm{tr}}$; a state $s_a$ for each $a\in\Sigma$; a state $s_{q,a}$ for each $q\in Q$ and $a\in\Sigma$; a state $s_{q,q',X}$ for each $(q,q',X)\in T_M$; and an error state $s_{\mathrm{err}}$.
- **Propositions.** $p_1$ is true only at $s_{\mathrm{gen}}$, $p_2$ only at $s_{\mathrm{tr}}$, and $\mathit{ok}$ at every state except $s_{\mathrm{err}}$.
- **Observations.** For $i\in\{1,2\}$, player $i$ confuses two states exactly when $p_i$ is true at both of them or at neither; player $3$ tells all states apart.
- **Actions.** An idle action $\iota$, an action $(q_0)$, every triple in $T_M$, and two branching actions $\mathrm{br}_1$ and $\mathrm{br}_2$. At every state, players $1$ and $2$ may play every action except $\mathrm{br}_1$ and $\mathrm{br}_2$. Player $3$ may play exactly $\mathrm{br}_1$ and $\mathrm{br}_2$ at $s_{\mathrm{init}}$, $s_{\mathrm{gen}}$ and $s_{\mathrm{tr}}$, and only $\iota$ at every other state.
- **Transitions.** Write a joint action as $(b_1,b_2,b_3)$, with $b_i$ the action of player $i$. At each state other than $s_{\mathrm{err}}$, the joint actions listed below lead to the stated states, and every other available joint action leads to $s_{\mathrm{err}}$; at $s_{\mathrm{err}}$ every available joint action leads back to $s_{\mathrm{err}}$.
  - At $s_{\mathrm{init}}$: $(\iota,\iota,\mathrm{br}_1)$ leads to $s'_{\mathrm{init}}$ and $(\iota,\iota,\mathrm{br}_2)$ to $s_{\mathrm{gen}}$.
  - At $s'_{\mathrm{init}}$: $(\iota,\iota,\iota)$ leads to $s_{\mathrm{lb}}$.
  - At $s_{\mathrm{lb}}$: $(\iota,(q_0),\iota)$ leads to $s'_{\mathrm{lb}}$.
  - At $s'_{\mathrm{lb}}$: $(\iota,\iota,\iota)$ leads to $s'_{\mathrm{lb}}$.
  - At $s_{\mathrm{gen}}$: $(\iota,\iota,\mathrm{br}_1)$ leads to $s_B$ and $(\iota,\iota,\mathrm{br}_2)$ to $s_{\mathrm{tr}}$.
  - At $s_{\mathrm{tr}}$: $(\iota,\iota,\mathrm{br}_1)$ leads to $s'_{\mathrm{tr}}$ and $(\iota,\iota,\mathrm{br}_2)$ to $s_{\mathrm{gen}}$.
  - At $s_a$, for $a\in\Sigma$: $(\iota,\iota,\iota)$ leads to $s_a$; for $(q,q',R)\in T_M$, the joint action $(\iota,(q,q',R),\iota)$ leads to $s_{q',a}$; for $(q,q',L)\in T_M$, the joint action $((q,q',L),\iota,\iota)$ leads to $s_{q',a}$; and at $s_B$ the joint action $(\iota,(q_0),\iota)$ also leads to $s_{q_0,B}$.
  - At $s_{q,a}$, for $q\in Q$ and $a\in\Sigma$: if $\delta(q,a)=(q',a',R)$, the joint action $((q,q',R),\iota,\iota)$ leads to $s_{a'}$; if $\delta(q,a)=(q',a',L)$, the joint action $(\iota,(q,q',L),\iota)$ leads to $s_{a'}$.
  - At $s'_{\mathrm{tr}}$: $(\iota,\iota,\iota)$ leads to $s'_{\mathrm{tr}}$; for $(q,q',R)\in T_M$, the joint action $((q,q',R),\iota,\iota)$ leads to $s_{q,q',R}$; for $(q,q',L)\in T_M$, the joint action $(\iota,(q,q',L),\iota)$ leads to $s_{q,q',L}$.
  - At $s_{q,q',R}$: $(\iota,(q,q',R),\iota)$ leads to $s'_{\mathrm{tr}}$. At $s_{q,q',L}$: $((q,q',L),\iota,\iota)$ leads to $s'_{\mathrm{tr}}$.

The targets $s_{q',a}$ of the two transitions at $s_a$ that bring the head onto the cell, and the joint action $(\iota,(q,q',L),\iota)$ at $s_{q,a}$ for a move to the left, are those of the source's Figures 3 to 5 and their explanation. Keeping the game at $s_{\mathrm{err}}$, where $\mathit{ok}$ is false, is the page's choice.

## Remarks

The source's claims beyond the statement above. Dima and Ţiplea say, in a preprint without a journal reference, that the coalition $\{1,2\}$ has a perfect recall strategy, which acts on the observations of each of its members, that keeps $\mathit{ok}$ true forever from $s_{\mathrm{init}}$ exactly when $M$ never halts on its blank tape (§3, the claim on p. 5, proved on pp. 11–16). Dima and Jamroga recall the game informally and add that the coalition's strategy can then be computed in polynomial time (§5.3, proof of Theorem 5.3).

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)

## Proof depends on

None.

## Sources

- Cătălin Dima and Ferucio Laurenţiu Ţiplea, *Model-checking ATL under imperfect information and perfect recall semantics is undecidable*, 2011, a preprint without a journal reference, read in [arXiv:1102.4225v1](https://arxiv.org/abs/1102.4225v1): §3, the Turing machines considered (p. 5) and their halting (p. 6), Figures 3 to 5 (pp. 7–9), the construction of the game structure (pp. 8–11), and the claim of §3 (p. 5) with the proof of correctness (pp. 11–16).
- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023 (not read; unverified); read in [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), whose numbering is used: §5.3, the proof of Theorem 5.3 (PDF pp. 7–8), which recalls the construction of Dima and Ţiplea informally.
