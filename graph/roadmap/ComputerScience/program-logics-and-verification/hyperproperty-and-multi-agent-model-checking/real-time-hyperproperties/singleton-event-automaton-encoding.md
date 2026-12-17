# Encoding timed events as singleton locations

Let $B$ be a timed automaton with a finite set $S$ of states, one initial state $s_0$, a final set $F\subseteq S$, a finite set $X$ of clocks, and finitely many transitions. Each transition $e=(s,\sigma,\Psi,R,s')$ goes from $s$ to $s'$, emits a set $\sigma$ of propositions from a finite alphabet $P$, tests a finite set $\Psi$ of clock constraints, and resets the clocks in $R\subseteq X$. Each constraint combines comparisons of one clock with natural-number constants by conjunction and disjunction. Clocks start at zero and increase at unit rate; all guard constraints are tested before the resets.

Define the interval automaton $B_{\mathrm{ib}}$ with disjoint copies of the states and transitions of $B$ as locations. The initial locations are the copy of $s_0$ and the copies of the transitions leaving $s_0$. A state location carries only its own fresh state proposition and has no clock invariant. A transition location for $e$ carries $\sigma$ and a fresh event marker $\#$; its invariant requires every constraint in $\Psi$ and requires $x_{\mathrm{sing}}=0$ for one fresh clock $x_{\mathrm{sing}}$. For each $e=(s,\sigma,\Psi,R,s')$, the only moves associated with $e$ are from the copy of $s$ to the copy of $e$, resetting just $x_{\mathrm{sing}}$, and from the copy of $e$ to the copy of $s'$, resetting just $R$. Neither move has a guard. Exactly the transition locations whose target belongs to $F$ are final.

An interval run starts at an initial location, follows the moves, and occupies each successive location on a nonempty interval of nonnegative real time. The first interval starts at and contains zero; consecutive intervals meet at a common endpoint that belongs to exactly one of them. A move occurs at that endpoint, and each location invariant holds throughout its interval. At a singleton location the incoming resets, if any, take effect before the invariant is tested, and the outgoing resets take effect afterward. Acceptance means that the last location is final.

## Depends on

- [Clock Constraint](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/clock-constraint.md)
- [Timed automata over finite timed words](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- Nabarun Deka, Minjian Zhang, Rohit Chadha and Mahesh Viswanathan, "Deciding Branching Hyperproperties for Real Time Systems", 2024 IEEE 37th Computer Security Foundations Symposium (CSF 2024), 2024, doi:10.1109/CSF61375.2024.00032, arXiv:2405.12104v1, Sections V-A and V-C, construction of the interval automaton before Lemma 12.
