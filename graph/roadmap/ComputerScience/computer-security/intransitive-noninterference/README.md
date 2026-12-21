# Intransitive noninterference

In a deterministic state-observed machine, an action can transmit its domain's view up to the point just before the action. TO-security asks whether the permitted transmissions suffice to determine each domain's observation.

- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)
- [Possibly transmitted view of a domain](possibly-transmitted-view.md)
- [TO-security by purges and transmitted views](to-security-by-purges-and-transmitted-views.md)
- [The TO-security decision problem](to-security-decision-problem.md)
- [The four-domain machine for a Post correspondence instance](pcp-machine-for-to-security.md)
- [Undecidability of TO-security for a fixed four-domain policy](undecidability-of-to-security-for-four-domains.md)
- [Checking TO-security of finite-state systems is undecidable](to-security-is-undecidable.md)

## Related topics

- [Purge of an action sequence](../information-flow/purge.md) uses the same domain filter. [Machine with security domains](../information-flow/domain-machine.md) and [Security for a policy](../information-flow/secure.md) concern outputs indexed by actions, rather than observations indexed by domains.
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md) and [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) give the conventions for the question and its decidability.

## Scope of the results

Eggert, van der Meyden, Schnoor and Wilke report polynomial-time tests for ordinary purge-based security (P), intransitive purge security (IP) and TA-security in the finite model. Their undecidability result for TO-security uses four domains. The extended version also discusses immediate transmission (ITO-security).

Eggert's dissertation states that checking TO-security remains undecidable for the fixed policy on $H,D,L$ with just $H\rightarrowtail D$, $D\rightarrowtail L$ and $L\rightarrowtail D$ besides the loops. This three-domain claim is separate from the four-domain theorem.

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §II.F, Definition 4 (TO-security), abstract and §§IV.A–C, Theorems 2–4 (polynomial time), §IV.D, Theorem 5 (four domains).
- The same authors, [*Complexity and Unwinding for Intransitive Noninterference*](https://arxiv.org/pdf/1308.1204v1), arXiv:1308.1204v1, 2013, §2.7, Definition 5 and §5.6, Theorem 5 (ITO-security).
- S. Eggert, [*Security via Noninterference: Analyzing Information Flows*](https://macau.uni-kiel.de/servlets/MCRFileNodeServlet/dissertation_derivate_00005763/diss-eggert.pdf), Kiel University dissertation, 2014, §5.5.1, Theorem 5.5.1 (three-domain claim). Attribution only.
