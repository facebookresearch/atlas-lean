# Checking TO-security of finite-state systems is undecidable

Whether a finite-state deterministic system is TO-secure for an intransitive information flow policy is undecidable, although the related notions of purge-based security, IP-security and TA-security can be checked in polynomial time.

**Theorem (Eggert, van der Meyden, Schnoor and Wilke).** There is no algorithm that decides, given a finite-state machine $M$ (by the finite tables of its transition, observation and domain functions) and a noninterference policy $\rightarrowtail$ on its finite set of domains, whether $M$ is [TO-secure](to-security-for-intransitive-policies.md) with respect to $\rightarrowtail$. It remains undecidable for a fixed policy on three domains, $H \rightarrowtail D$, $D \rightarrowtail L$ and $L \rightarrowtail D$ with reflexivity (Theorem 5.5.1 of Eggert's thesis).

The extended version of the conference paper reduces from the Post correspondence problem (its Theorem 4): for the fixed policy on four domains $A \rightarrowtail C$, $A \rightarrowtail D$, $B \rightarrowtail C$, $C \rightarrowtail D$ (with reflexivity) it builds a machine that is TO-secure iff the instance has no solution.

## Depends on

- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Expansion

The proof reduces from the Post correspondence problem over an alphabet with at least two letters, which is undecidable already over a two-letter alphabet. In both directions it also uses van der Meyden's characterization of TO-security by purges and transmitted views (Proposition 1 in Section 2.6 of the source, which cites it from van der Meyden and does not prove it; also Proposition 1 in Section 3 of his preliminary report). A good expansion links a page for that characterization. From an instance $(U_1, \dots, U_n)$, $(W_1, \dots, W_n)$ it builds a finite-state machine for the policy on domains $A, B, C, D$ with $A \rightarrowtail C$, $A \rightarrowtail D$, $B \rightarrowtail C$ and $C \rightarrowtail D$ (plus reflexivity). Domain $A$ guesses a word letter by letter; $B$ chooses whether it is to be compared with a sequence of $U_i$ or of $W_i$ and guesses the indices; $C$ observes the indices and declares when the word is complete; $D$ observes nothing until then and afterwards observes whether $A$'s word matches $B$'s index sequence. The machine is built so that the security condition holds for $A$, $B$ and $C$, so whether it is TO-secure depends only on how $D$'s observations relate to the actions and views of $A$ and $C$; the source shows that it fails to be TO-secure exactly when the instance has a solution. Theorem 4 of the extended version states the result already for a fixed policy with four domains, so the undecidability does not come from complex policies. It deduces from it that no first-order unwinding conditions on binary relations over states can be sound and complete for TO-security, since such conditions can be checked in polynomial time. It also shows, by a reduction from TO-security, that the variant ITO-security is undecidable. For the same machine model, P-security, IP-security and TA-security are decidable in polynomial time, and even in nondeterministic logarithmic space.

## Sources

- Sebastian Eggert, Ron van der Meyden, Henning Schnoor and Thomas Wilke, "The Complexity of Intransitive Noninterference", in *2011 IEEE Symposium on Security and Privacy (S&P 2011)*, IEEE Computer Society, 2011, pp. 196–211, <https://doi.org/10.1109/SP.2011.30>, whose abstract states that checking TO-security is undecidable; read as the extended version arXiv:1308.1204v1, "Complexity and Unwinding for Intransitive Noninterference", <https://arxiv.org/abs/1308.1204v1>: Theorem 4 in Section 5.5 ("TO-security") with its proof, and Theorem 5 in Section 5.6 ("ITO-security"), in the numbering of that version.
- Sebastian Eggert, *Security via Noninterference: Analyzing Information Flows*, doctoral dissertation, Kiel University, 2014 (Kiel Computer Science Series 2014/7), read at <https://macau.uni-kiel.de/servlets/MCRFileNodeServlet/dissertation_derivate_00005763/diss-eggert.pdf>: Theorem 5.5.1 in Section 5.5.1 (undecidability of TO-security for a fixed policy with three agents, improving the four-agent result of the conference paper).
- Ron van der Meyden, "What, Indeed, is Intransitive Noninterference? (Preliminary Report)", University of New South Wales, read at <https://cgi.cse.unsw.edu.au/~meyden/research/rw2.pdf>: Proposition 1 in Section 3 (the characterization of TO-security).
