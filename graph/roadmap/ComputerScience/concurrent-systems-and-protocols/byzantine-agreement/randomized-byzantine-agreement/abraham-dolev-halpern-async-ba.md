# Abraham–Dolev–Halpern almost-surely terminating polynomial asynchronous Byzantine agreement for n > 3t

In an asynchronous system with private channels, Byzantine agreement among n > 3t processes, t of them faulty, has a protocol that terminates with probability 1 and has expected computation, memory, message size and number of messages polynomial in n; it rests on shunning verifiable secret sharing.

**Theorem (Abraham, Dolev and Halpern, 2008).** Consider an asynchronous system of $n$ processes with secure private channels between nonfaulty processes, in which every message that is actually sent from a nonfaulty process to a nonfaulty process is eventually delivered after an arbitrary finite delay (faulty processes are not required to send anything), and at most $t$ of the processes are faulty and behave arbitrarily. An adversary fixes the faulty processes, the protocols they run, and a scheduling protocol that chooses the delay of each message as a function of the history; together with the inputs this determines a distribution on runs. If $n > 3t$, there is a Byzantine agreement protocol with the following properties:

1. (optimal resilience) it works whenever $n > 3t$;
2. (almost-sure termination) with probability $1$, all nonfaulty processes terminate;
3. (polynomial efficiency) the expected computation time, memory consumption, message size and number of messages are polynomial in $n$.

In every run no two nonfaulty processes output different values, and the output satisfies the validity condition of Byzantine agreement. The source's analysis gives expected running time $O(n^2)$, measured in asynchronous time (the duration of a run normalized by the maximal delay of the messages delivered in it), not in real time, which may be unbounded. Earlier protocols achieved only two of the three properties: Bracha's protocol is not polynomially efficient, the Feldman–Micali asynchronous protocol needs $n > 4t$, and the Canetti–Rabin protocol terminates only with probability $1 - \varepsilon$.

## Expansion

The protocol follows the Canetti–Rabin reduction of Byzantine agreement to a common coin and of the coin to verifiable secret sharing, replacing their asynchronous VSS by *shunning* VSS (SVSS). In SVSS, an invocation either satisfies the usual validity and binding properties, or some nonfaulty process starts ignoring ("shunning") some faulty process from that invocation on. SVSS is built from a moderated weak variant (MW-SVSS) in which a dealer shares a bivariate polynomial of degree $t$ over a field with more than $n$ elements, pairs of processes commit to the entries $f(i, j)$ and $f(j, i)$, and a detection-and-message-management layer makes processes ignore messages from parties that owe them expected messages. From SVSS one obtains a shunning common coin (each value with probability at least $1/4$ unless a new faulty process is shunned), and since there are at most $t(n - t)$ pairs of a nonfaulty process shunning a faulty one, only $O(n^2)$ rounds can fail, giving the expected $O(n^2)$ bound.

A formalization needs Bracha's reliable broadcast, the SVSS properties (termination, validity, binding, hiding) with their shunning clauses, the probabilistic run model determined by the adversary, and the reduction lemmas from Canetti's thesis that the source invokes.

Key unstated prerequisites needed before this node is ready for formalization:

- Byzantine reliable broadcast for $n > 3t$ in the asynchronous model.
- Bivariate polynomial secret sharing of degree $t$ over a finite field with more than $n$ elements, and its hiding property.
- The shunning verifiable secret sharing properties, and the counting bound $t(n - t)$ on shunning events.
- The shunning common coin (Definition 2 of the arXiv version) and its success probability $1/4$.
- The Canetti–Rabin reductions from AVSS to a common coin and from a common coin to Byzantine agreement.

## Depends on

- [Asynchronous binary Byzantine agreement and common coins](../asynchronous-byzantine-agreement-and-dag-protocols/asynchronous-binary-byzantine-agreement.md)

## Proof depends on

- [Asynchronous binary Byzantine agreement and common coins](../asynchronous-byzantine-agreement-and-dag-protocols/asynchronous-binary-byzantine-agreement.md)
- [Bracha's Byzantine reliable broadcast](../../replication-and-consistency/bracha-s-byzantine-reliable-broadcast.md)
- [Canetti–Rabin asynchronous Byzantine agreement with optimal resilience and polynomial complexity](canetti-rabin-fast-asynchronous-ba.md)

## Sources

- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An almost-surely terminating polynomial protocol for asynchronous Byzantine agreement with optimal resilience", *Proceedings of the 27th ACM Symposium on Principles of Distributed Computing (PODC 2008)*, 2008, 405–414, [https://doi.org/10.1145/1400751.1400804](https://doi.org/10.1145/1400751.1400804) (main result, stated in the abstract).
- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An Almost-Surely Terminating Polynomial Protocol for Asynchronous Byzantine Agreement with Optimal Resilience", arXiv version of the PODC 2008 paper, [arXiv:0808.1505v1](https://arxiv.org/abs/0808.1505v1) (Theorem 1 in Section 5; Lemma 4 for the shunning common coin; Sections 2–4 for SVSS; numbering of this version).
