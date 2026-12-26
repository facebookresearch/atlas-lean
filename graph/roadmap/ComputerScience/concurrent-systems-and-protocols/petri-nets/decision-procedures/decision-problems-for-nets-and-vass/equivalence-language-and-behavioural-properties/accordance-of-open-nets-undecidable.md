# Accordance of open nets with unbounded message queues is undecidable

An open net is a Petri net with input and output places through which it communicates asynchronously with its environment. One open net accords with another if it can replace it without breaking a behavioral property of the overall system. Without an a priori bound on pending messages, accordance is undecidable for deadlock freedom, responsiveness and weak termination.

**Setting (Müller, Stahl and Vogler).** A net $(P, T, F, m_N, \Omega)$ has finite disjoint sets of places and transitions, a flow relation $F \subseteq (P \times T) \cup (T \times P)$, an initial marking $m_N$ and a set $\Omega$ of final markings. An *open net* is a tuple $(P, T, F, m_N, I, O, \Omega)$ such that $(P \uplus I \uplus O, T, F, m_N, \Omega)$ is a net, every place of $I \uplus O$ is unmarked in $m_N$ and in every final marking, input places $p \in I$ have empty preset, output places $p \in O$ have empty postset, and $I = \emptyset$ if and only if $O = \emptyset$ (Definition 3 of the source); interface places are unbounded message buffers, and $N$ is *closed* if $I = O = \emptyset$. Two open nets are *interface-equivalent* if they have the same input and output places. They are *composable* if their sets of places and transitions intersect exactly in $(I_1 \cap O_2) \uplus (I_2 \cap O_1)$, and the remaining input places $(I_1 \uplus I_2) \setminus (O_1 \uplus O_2)$ and output places $(O_1 \uplus O_2) \setminus (I_1 \uplus I_2)$ are both empty or both nonempty; their composition $N_1 \oplus N_2$ merges the shared places, which become internal places (Definition 4). For the closed composition, a marking is *dead* if no transition is enabled, and *f-dead* if additionally it is not final; it is *responsive* if a transition producing on a former interface place can be enabled from it, *weakly terminating* if a final marking is reachable, and *f-responsive* if responsive or weakly terminating. $N_1$ and $N_2$ are deadlock free (f-deadlock free, responsive, f-responsive, weakly terminating) if $N_1 \oplus N_2$ is closed and every reachable marking is not dead (not f-dead, responsive, f-responsive, weakly terminating). For $x \in \{\mathit{df}, \mathit{fdf}, r, \mathit{fr}, \mathit{wt}\}$, an open net $C$ is an *$x$-controller* of $N$ if $N$ and $C$ have property $x$, and $\mathit{Impl}$ *$x$-accords* with an interface-equivalent $\mathit{Spec}$ if every $x$-controller of $\mathit{Spec}$ is an $x$-controller of $\mathit{Impl}$.

**Theorem (Müller, Stahl and Vogler).** For interface-equivalent open nets $\mathit{Impl}$ and $\mathit{Spec}$, $x$-accordance is undecidable for each $x \in \{\mathit{df}, \mathit{fdf}, r, \mathit{fr}, \mathit{wt}\}$. Moreover, the coarsest precongruences contained in $r$-accordance and in $\mathit{fr}$-accordance, with respect to the composition $\oplus$ above (Definition 8), are undecidable.

Accordance for deadlock freedom and for responsiveness is decidable when a bound on the number of pending messages is known in advance.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../../liveness-and-deadlock-freedom.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Labeled environment of an open net](open-net-environment.md)
- [Stop-dead traces for deadlock freedom](stop-dead-traces.md)
- [Stop-dead traces for responsiveness](responsive-stop-dead-traces.md)
- [Accordance with no final markings detects absence of a weakly terminating controller](weak-termination-empty-finals-reduction.md)

## Expansion

The labeled environment supplies the interpretation of open-net traces, and the two stop-dead definitions specify the trace sets for deadlock freedom and responsiveness. The remaining reduction steps are to construct two labeled nets simulating a two-counter machine, including zero branches that can fire incorrectly and transitions that detect those branches; to convert the constructed nets into open nets by replacing visible actions with interface places while preserving the relevant traces; and to show that the resulting nets accord exactly on nonhalting inputs. The deadlock-freedom and responsiveness characterizations by trace inclusion (Theorems 10 and 17) remain prerequisites distinct from the trace definitions. For the two responsive precongruences, the remaining ingredients are the impossible-futures characterization and its final-marking variant, the bisimilarity and language-inclusion implications used to obtain the nonhalting comparison, and the coincidence of the two precongruences on nets with no final markings. For weak termination, the empty-final-set comparison supplies the reduction; the remaining prerequisite is the undecidability of whether an open net has any weakly terminating controller.

## Sources

- Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance for open systems with unbounded message queues", Information Processing Letters 114(12), pp. 663–669, 2014, <https://doi.org/10.1016/j.ipl.2014.07.010>; Definitions 1–8 and Theorems 15, 19, 22 and 23 of the preprint version, read in the open-access copy at <https://pure.tue.nl/ws/files/3837857/585319286671463.pdf>.
