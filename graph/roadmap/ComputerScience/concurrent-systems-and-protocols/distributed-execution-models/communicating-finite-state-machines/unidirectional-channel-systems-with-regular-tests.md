# Reachability for unidirectional channel systems with regular tests is undecidable

In a unidirectional channel system, a sender writes to one reliable and one lossy FIFO channel that a receiver reads. Reachability is decidable for such systems, but it becomes undecidable once the sender may test channel contents, already with parity tests or head tests on the reliable channel.

**Setting (Jančar, Karandikar and Schnoebelen).** A *unidirectional channel system with tests* (UCST) is $S = (\mathit{Ch}, M, Q_1, \Delta_1, Q_2, \Delta_2)$ with a finite message alphabet $M$, disjoint finite state sets $Q_1$ of Sender and $Q_2$ of Receiver, finite rule sets $\Delta_1, \Delta_2$, and two channels $\mathit{Ch} = \{\mathtt{r}, \mathtt{l}\}$, where $\mathtt{r}$ is reliable and $\mathtt{l}$ is lossy. A rule $(q, c, \alpha, q')$ of Sender (respectively Receiver) changes its state from $q$ to $q'$ and performs an action $\alpha$ on channel $c$: a *test* that the contents of $c$ belong to a regular language $R \subseteq M^\ast$, sending (respectively reading) a message $a \in M$, or nothing. A configuration $(q_1, q_2, u, v)$ consists of the two states and the contents $u$ of $\mathtt{r}$ and $v$ of $\mathtt{l}$; writes append at the end, reads remove from the front, and a *message loss* step deletes one occurrence of a message from $v$ at any time. *E-E-Reach* asks, given a UCST and states $p_{\mathrm{init}}, p_{\mathrm{fin}} \in Q_1$, $q_{\mathrm{init}}, q_{\mathrm{fin}} \in Q_2$, whether there is a run from $(p_{\mathrm{init}}, q_{\mathrm{init}}, \varepsilon, \varepsilon)$ to $(p_{\mathrm{fin}}, q_{\mathrm{fin}}, \varepsilon, \varepsilon)$. For a set $\mathcal{T}$ of regular languages, $\mathrm{UCST}[\mathcal{T}]$ allows only tests from $\mathcal{T}$; $\mathcal{P} = \{(MM)^\ast, M(MM)^\ast\}$ are the *parity tests* and $\mathcal{H} = \{a M^\ast : a \in M\}$ the *head tests*. $\mathrm{UCST}[\mathcal{P}^{\mathtt{r}}_1]$ and $\mathrm{UCST}[\mathcal{H}^{\mathtt{r}}_1]$ restrict these tests to Sender testing channel $\mathtt{r}$.

**Theorem (Jančar, Karandikar and Schnoebelen).** E-E-Reach is undecidable for $\mathrm{UCST}[\mathcal{P}^{\mathtt{r}}_1]$ and for $\mathrm{UCST}[\mathcal{H}^{\mathtt{r}}_1]$.

Without tests, E-E-Reach is decidable (a result of Chambart and Schnoebelen). The same paper shows that generalized reachability stays decidable with emptiness and non-emptiness tests, while recurrent reachability is $\Sigma^0_1$-complete already with emptiness tests by Sender on $\mathtt{r}$.

## Depends on


- [Lossy channel systems](lossy-channel-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Unidirectional channel systems with regular tests](unidirectional-channel-system-semantics.md)

## Proof depends on


- [Sender parity tests simulate a queue automaton](parity-tests-simulate-queue-automata.md)
- [Opposite-color head tests acknowledge a read with a successor](head-test-read-acknowledgment.md)

## Expansion

The parity simulation gives the run correspondence: Sender writes directly to the reliable channel, and a simulated read completes only when Receiver removes the requested head letter and Sender observes the parity change. A lost request or a mismatched head cannot complete the read.

Two proof steps remain. First, establish undecidability of empty-to-empty reachability for queue automata, or establish undecidability of control-state reachability and give the reduction to the empty-to-empty form used here. Second, complete the head-test simulation. The opposite-color acknowledgment detects a proxy read when a successor message remains, but does not detect removal of the last message. The full construction must handle that case and prove the empty-to-empty run correspondence, including that a lost request or an incorrect head cannot yield a spurious completed read.

## Sources

- Petr Jančar, Prateek Karandikar and Philippe Schnoebelen, "On Reachability for Unidirectional Channel Systems Extended with Regular Tests", Logical Methods in Computer Science 11(2), 2015, <https://doi.org/10.2168/LMCS-11(2:2)2015>; Section 2 (UCSTs, operational semantics and reachability problems), the undecidability theorem of Section 3 ("Testing channels and the undecidability of reachability") and the recurrent reachability theorem of the section on two undecidable problems for UCST with emptiness and non-emptiness tests, read in arXiv:1406.5067v5, <https://arxiv.org/abs/1406.5067v5>.
