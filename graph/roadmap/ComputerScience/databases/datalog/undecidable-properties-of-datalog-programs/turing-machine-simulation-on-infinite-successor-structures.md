# Datalog simulates Turing machines on an infinite successor structure

**Lemma.** Let $M$ be a deterministic single-tape Turing machine with a finite state set $Q$, initial state $q_0\in Q$, designated halt state $q_h\in Q$, and finite tape alphabet $\Gamma$ containing the blank symbol $\square$. The tape has cells indexed by $\mathbb N=\{0,1,\ldots\}$, all initially blank, and the head starts at cell $0$. The transition function is total on $(Q\setminus\{q_h\})\times\Gamma$ and takes values in $Q\times\Gamma\times\{\mathrm L,\mathrm R,\mathrm{stay}\}$, giving the next state, the symbol written, and the head movement. A left move from cell $0$ leaves the head there, and there is no transition from $q_h$.

From the finite description of $M$ one can effectively construct a finite Datalog program $\Pi_M$ with extensional symbols only $S$ and $N$ and with a nullary intensional symbol $\operatorname{accept}$. For every infinite successor structure $\mathcal B=(B,S^{\mathcal B},N^{\mathcal B})$,

$$
\operatorname{accept}_\infty^{\Pi_M,\mathcal B}\ne\varnothing
\quad\Longleftrightarrow\quad M\text{ reaches }q_h.
$$

## Depends on

- [Successor structures](successor-structures.md)
- [Datalog nonemptiness over a fixed structure](datalog-nonemptiness-over-a-fixed-structure.md)

## Proof depends on

- [Models of a Datalog program are the pre-fixpoints of its immediate consequence operator](../fixpoint-semantics/models-of-a-datalog-program-are-pre-fixpoints-of-tp.md)

## Proof

Write the successor chain as $b_0,b_1,\ldots$. The element $b_i$ indexes both time $i$ and cell $i$. All variables in the rules range over $B$. Use unary intensional predicates $\operatorname{state}_q(t)$ for $q\in Q$, and binary intensional predicates $\operatorname{cursor}(t,x)$ and $\operatorname{symbol}_\sigma(t,x)$ for $\sigma\in\Gamma$, recording respectively the state at time $t$, the head position at time $t$, and the symbol in cell $x$ at time $t$.

First generate the unary predicate $\operatorname{cell}$ and binary predicates $\operatorname{less}$ and $\operatorname{different}$:

$$
\begin{aligned}
\operatorname{cell}(x)&\leftarrow N(x),\\
\operatorname{cell}(y)&\leftarrow \operatorname{cell}(x),S(x,y),\\
\operatorname{less}(x,y)&\leftarrow S(x,y),\\
\operatorname{less}(x,z)&\leftarrow \operatorname{less}(x,y),S(y,z),\\
\operatorname{different}(x,y)&\leftarrow \operatorname{less}(x,y),\\
\operatorname{different}(x,y)&\leftarrow \operatorname{less}(y,x).
\end{aligned}
$$

At the least fixed point these describe all cells, pairs of indices in strictly increasing order, and pairs of distinct indices, respectively. Indeed, each index is reached from $b_0$ in finitely many successor steps, and there is a nonempty successor path from $b_i$ to $b_j$ exactly when $i<j$.

Initialize the computation and record halting by the rules

$$
\begin{aligned}
\operatorname{state}_{q_0}(t)&\leftarrow N(t),\\
\operatorname{cursor}(t,t)&\leftarrow N(t),\\
\operatorname{symbol}_{\square}(t,x)&\leftarrow N(t),\operatorname{cell}(x),\\
\operatorname{accept}()&\leftarrow \operatorname{state}_{q_h}(t).
\end{aligned}
$$

Also include $\operatorname{state}_q(t)\leftarrow\operatorname{state}_q(t)$ for every $q\in Q$ and $\operatorname{symbol}_\sigma(t,x)\leftarrow\operatorname{symbol}_\sigma(t,x)$ for every $\sigma\in\Gamma$. These self-loop rules put every state and symbol predicate in a rule head, even if no transition enters that state or writes that symbol. They hold in every interpretation and produce no new tuples. All other auxiliary predicates already appear in rule heads, so the only extensional symbols are $S$ and $N$.

For each transition from state $q$ reading $\sigma$ to state $q'$ writing $\tau$ and moving in direction $d$, let $G(t,u,h)$ abbreviate the conjunction $\operatorname{state}_q(t),\operatorname{cursor}(t,h),\operatorname{symbol}_\sigma(t,h),S(t,u)$ in the rule bodies below, not a new relation symbol. Here $u$ is the next time and $h$ is the current head cell. Include the following rules, with one copy rule for each $\gamma\in\Gamma$:

$$
\begin{aligned}
\operatorname{state}_{q'}(u)&\leftarrow G(t,u,h),\\
\operatorname{symbol}_\tau(u,h)&\leftarrow G(t,u,h),\\
\operatorname{symbol}_\gamma(u,x)&\leftarrow G(t,u,h),\operatorname{different}(h,x),\operatorname{symbol}_\gamma(t,x).
\end{aligned}
$$

For $d=\mathrm R$, add $\operatorname{cursor}(u,k)\leftarrow G(t,u,h),S(h,k)$. For $d=\mathrm{stay}$, add $\operatorname{cursor}(u,h)\leftarrow G(t,u,h)$. For $d=\mathrm L$, add both $\operatorname{cursor}(u,k)\leftarrow G(t,u,h),S(k,h)$ and $\operatorname{cursor}(u,h)\leftarrow G(t,u,h),N(h)$. The two left-move rules apply to disjoint cases: a cell with a predecessor, and the first cell. No transition rules originate at $q_h$.

To see that the rules derive only genuine computation facts, interpret the three families of computation predicates by the configurations of the actual run, including its halting configuration if it has one, and with no computation facts after that configuration. Interpret the auxiliary predicates as above and $\operatorname{accept}$ as containing $()$ exactly when the run reaches $q_h$. This interpretation satisfies the rules: initialization describes the blank tape; a true transition body refers to an actual nonhalting configuration; and the update and copy rules together yield that configuration's unique successor. The least fixed point is contained in this model.

Conversely, all facts of the initial configuration belong to the least fixed point. If all facts of a nonhalting configuration belong to it, closure under the transition rules gives the next state, the next head position, and the symbol at each cell: the write rule handles the old head cell and the copy rule handles every other cell individually. Induction on the number of machine steps therefore gives all facts of every reached configuration. The rule for $\operatorname{accept}()$ now proves the stated equivalence, including when $q_0=q_h$.

## Sources

- Martin Grohe and Goetz Schwandtner, “The Complexity of Datalog on Linear Orders,” *Logical Methods in Computer Science* 5(1), Paper 4 (2009), <https://arxiv.org/pdf/0902.1179v2>, Section 4, p. 6, Turing machine simulation using the symbol, cursor, state, and accept predicates; Proposition 4.3 (p. 7) applies that simulation to the infinite successor case. The rules above spell out the sketch for a blank one-sided tape and a designated halt state. Section 2.1 (p. 3) gives the syntactic distinction between intensional and extensional symbols.
