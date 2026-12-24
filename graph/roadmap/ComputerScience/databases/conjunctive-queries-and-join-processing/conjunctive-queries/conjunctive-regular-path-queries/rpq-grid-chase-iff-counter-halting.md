# The grid chase satisfies the machine query exactly when the two-counter machine halts

Let $M$ be a deterministic machine with a finite state set, initial state $q_0$, halting state $q_h$, and two counters $C_x,C_y$ taking values in $\{0,1,2,\ldots\}$. Each state $q$ has an instruction $(C,d,q_t,q_f)$, where $C$ is one of the two counters, $d\in\{-1,1\}$, and $q_t,q_f$ are states of $M$. If $C=0$, the instruction increments $C$ and goes to $q_t$; otherwise it adds $d$ to $C$ and goes to $q_f$. The other counter is unchanged. Halting means reaching $q_h$.

Build a finite automaton $A_M$ with the states of $M$ and four fresh auxiliary states per instruction, all distinct across instructions. Its initial state is $q_0$, and its only accepting state is $q_h$. For the instruction at $q$, give it exactly two three-transition branches from $q$, using two private intermediate states on each branch. One branch ends at $q_t$ and has labels $Z_C,Z_C,I_C$; the other ends at $q_f$ and has labels $D_C,I_C,L_{C,d}$, where $L_{C,1}=I_C$ and $L_{C,-1}=D_C$. For $C_x$ the labels $(Z_C,I_C,D_C)$ are $(\mathrm{XZero},\mathrm{IncX},\mathrm{DecX})$; for $C_y$ they are $(\mathrm{YZero},\mathrm{IncY},\mathrm{DecY})$. There are no other transitions.

Let $Q_M$ be the Boolean regular path query asking for a directed walk, with repeated vertices allowed, whose label word is $\mathrm{XZero}\,\mathrm{YZero}\,w$ for some word $w$ accepted by $A_M$. Then

$$
\operatorname{Ch}(D_{\mathrm{grid}},\mathcal R_{\mathrm{grid}})\models Q_M
\quad\Longleftrightarrow\quad
M\text{ reaches }q_h\text{ from }q_0\text{ with both counters initially zero}.
$$

## Depends on

- [The fixed grid ruleset for the regular path query reduction](rpq-grid-ruleset.md)
- [Regular path query entailment under existential rules](regular-path-queries-under-existential-rules.md)

## Proof depends on

None.

## Sources

- Piotr Ostropolski-Nalewaja and Sebastian Rudolph, "The Sticky Path to Expressive Querying: Decidability of Navigational Queries under Existential Rules", KR 2024, doi:10.24963/kr.2024/54; arXiv:2407.14384v1, Section 3, p. 7 (machine instructions), and Sections 3.3–3.4, Figure 2, Lemma 10 and Observation 11, pp. 10–12.
