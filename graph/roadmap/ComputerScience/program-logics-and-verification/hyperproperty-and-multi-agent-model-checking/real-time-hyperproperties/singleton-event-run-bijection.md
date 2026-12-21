# Singleton event locations preserve accepting runs bijectively

Let $B$ be an event-labelled timed automaton and $B_{\mathrm{ib}}$ its singleton-event encoding. On the event side, consider nonempty accepting runs: a run takes $n\ge 1$ transitions $e_1,\ldots,e_n$ through states $s_0,\ldots,s_n$ at real times $0\le t_1<\cdots<t_n$, obeying the guards and resets and ending with $s_n$ final. Encode such a run by occupying the location for $e_i$ on $[t_i,t_i]$ for every $1\le i\le n$, and the location for $s_i$ on $(t_i,t_{i+1})$ for every $1\le i<n$. Prepend the location for $s_0$ on $[0,t_1)$ if $t_1>0$; if $t_1=0$, start at the location for $e_1$. End at the location for $e_n$. This map is a bijection from the nonempty accepting event runs of $B$ to the accepting interval runs of $B_{\mathrm{ib}}$.

## Depends on

- [Encoding timed events as singleton locations](singleton-event-automaton-encoding.md)
- [Timed automata over finite timed words](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)

## Proof depends on

None.

## Sources

- Nabarun Deka, Minjian Zhang, Rohit Chadha and Mahesh Viswanathan, "Deciding Branching Hyperproperties for Real Time Systems", 2024 IEEE 37th Computer Security Foundations Symposium (CSF 2024), 2024, doi:10.1109/CSF61375.2024.00032, arXiv:2405.12104v1, Section V-C, Lemma 12.
