# Martens-Niewerth-Trautner: trichotomy for regular trail queries

For every regular language L, deciding whether an edge-labelled graph has a trail, a path without repeated edges, from s to t whose label is in L is in AC0 if L is finite, NL-complete if L is infinite and in the class Ttract, and NP-complete otherwise.

**Theorem (Martens, Niewerth and Trautner, 2020).** Fix a finite alphabet $\Sigma$. A *graph* is $G = (V, E)$ with $V$ finite and $E \subseteq V \times \Sigma \times V$. A path $(v_0, a_1, v_1)(v_1, a_2, v_2) \cdots (v_{m-1}, a_m, v_m)$ of edges of $E$, with $m \ge 0$, is a *trail* if its $m$ edges are pairwise distinct; it *matches* a language $L \subseteq \Sigma^*$ if $a_1 \cdots a_m \in L$ (the empty path at $v_0$ matches $L$ iff $\varepsilon \in L$). For a regular language $L$, the problem $\mathrm{RTQ}(L)$ asks, given a graph $G$ and nodes $s, t$, whether some trail from $s$ to $t$ matches $L$; $L$ is fixed, so complexity is data complexity.

A regular language $L$ belongs to $\mathrm{T}_{\mathrm{tract}}$ if it is *closed under left-synchronized power abbreviations*: there is $n \in \mathbb N$ such that for all words $w_\ell, w_m, w_r \in \Sigma^*$, every letter $a \in \Sigma$ and all words $w_1 = a w_1'$, $w_2 = a w_2'$,

$$
w_\ell \, w_1^{n} \, w_m \, w_2^{n} \, w_r \in L \implies w_\ell \, w_1^{n} \, w_2^{n} \, w_r \in L .
$$

For example, $(ab)^*$ and $(abc)^*$ belong to $\mathrm{T}_{\mathrm{tract}}$, while $a^* b a^*$, $(aa)^*$ and $(aba)^*$ do not. Then, for every regular language $L$:

1. if $L$ is finite, then $\mathrm{RTQ}(L) \in \mathsf{AC}^0$;
2. if $L$ is infinite and $L \in \mathrm{T}_{\mathrm{tract}}$, then $\mathrm{RTQ}(L)$ is $\mathsf{NL}$-complete;
3. if $L \notin \mathrm{T}_{\mathrm{tract}}$, then $\mathrm{RTQ}(L)$ is $\mathsf{NP}$-complete.

Moreover, deciding whether a given regular language belongs to $\mathrm{T}_{\mathrm{tract}}$ is $\mathsf{NL}$-complete when the language is given by a DFA and $\mathsf{PSPACE}$-complete when it is given by an NFA or a regular expression.

## Expansion

For a finite language, a trail of bounded length is described by a first-order formula that also checks that no edge repeats, which places the problem in $\mathsf{AC}^0$ (§4.1). Hardness for infinite $L$ is by reduction from reachability.

The $\mathsf{NL}$ upper bound for infinite $L \in \mathrm{T}_{\mathrm{tract}}$ (§4.2) does not shorten matching walks to trails. Already for the single $a$-loop at $s = t$ and $L = a^2 a^*$, which lies in $\mathrm{T}_{\mathrm{tract}}$, there is a matching walk but no matching trail. Instead it searches for a trail of a special shape. Let $A_L$ be the minimal DFA, with $N$ states, and $K = N^2$. A component $C$ of $A_L$ is a long-run component of a path if the stretch between the first edge read from $C$ and the last edge read into $C$ has length more than $K$ (Definition 4.2). By Lemma 4.3, two runs that stay in $C$ and read the same word of length $N^2$ end in the same state. So the summary of a trail (Definition 4.4) replaces each long-run stretch by an abbreviation $(C, (v, q), e_K \cdots e_1)$: the component, the start node and state, and the last $K$ edges. Its length is $O(N^3)$, a constant. Any completion of the summary of a matching trail again matches $L$ (Corollary 4.6). Candidate summaries (Definition 4.5) are sequences of at most $N$ distinct edges and abbreviations with distinct components. Lemma 4.7 finds, in $\mathsf{NL}$, a shortest trail matching one abbreviation inside a given edge set.

To make the pieces edge-disjoint, the local edge domains $\mathrm{Edge}_i$ (Definition 4.8) are defined inductively: $\mathrm{Edge}_i$ is the set of edges used by trails from $v$, inside the remaining edges $E_i$, of length at most $m_i - K$, that stay in $C$. Here $m_i$ is the minimal length of a trail matching $\alpha_i$ inside $E_i$. A trail is admissible if it is a completion of a candidate summary whose $i$-th piece uses only edges of $\mathrm{Edge}_i$ plus the abbreviation's last $K$ edges (Definition 4.9). Every shortest matching trail is admissible (Lemma 4.10), so a matching trail exists if and only if an admissible one does. Membership $e \in \mathrm{Edge}_i$ is decidable in $\mathsf{NL}$ (Lemma 4.11). The algorithm guesses a candidate summary, of constant size, and completes each abbreviation inside its local edge domain with Lemma 4.7, which gives $\mathsf{NL}$ (Lemma 4.12).

For $L \notin \mathrm{T}_{\mathrm{tract}}$, $\mathsf{NP}$-hardness is by reduction from the two edge-disjoint paths problem (§4.3), and membership in $\mathsf{NP}$ is by guessing the trail, whose length is at most $\lvert E \rvert$. The recognition bounds for DFAs, NFAs and regular expressions are Theorem 5.1 of the source; they are cited here, not rederived.

Key unstated prerequisites needed before this node is ready for formalization:

- Trails versus walks and simple paths, runs of the minimal DFA on paths, and components of $A_L$.
- Lemma 4.3 (synchronization inside a component), summaries and candidate summaries, local edge domains, admissible trails, and Lemmas 4.7, 4.10, 4.11 and 4.12.
- $\mathsf{NP}$-completeness of the two edge-disjoint paths problem in directed graphs and $\mathsf{NL}$-completeness of reachability.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- W. Martens, M. Niewerth and T. Trautner, "A trichotomy for regular trail queries", 37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020), LIPIcs 154, Schloss Dagstuhl, 2020, Paper 7, [doi:10.4230/LIPIcs.STACS.2020.7](https://doi.org/10.4230/LIPIcs.STACS.2020.7) (Definitions 3.4 and 3.6, Theorem 3.5, Theorem 4.1 with §4.1–4.3, Definitions 4.2–4.9, Lemma 4.3, Corollary 4.6, Lemmas 4.7 and 4.10–4.12, and Theorem 5.1; numbering of the LIPIcs version).
