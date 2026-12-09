# Optimal and p-optimal propositional proof systems

A propositional proof system is optimal if it simulates every propositional proof system, up to a polynomial increase in proof length, and p-optimal if it p-simulates every propositional proof system.

Fix a formula encoding $e$ over a finite alphabet $\Delta$. Formulas have natural-number variables and a distinguished bottom atom interpreted as false. The language $\mathrm{TAUT}_e$ consists only of words assigned by $e$ to formulas true under every such Boolean valuation. No efficiency condition is imposed on $e$ itself. Proof and formula alphabets have canonical bitstring encodings. Lengths count alphabet symbols, while polynomial time uses the induced canonical bitstring encodings.

Let $P$ and $Q$ be propositional proof systems for this same encoding, that is, total polynomial-time functions from words over finite proof alphabets $\Gamma$ and $\Gamma'$ onto $\mathrm{TAUT}_e$. Their proof alphabets may differ. Write $Q\le P$ ($P$ _simulates_ $Q$) if there is a polynomial $p$ with natural coefficients such that every $Q$-proof $\pi$ has a $P$-proof $\rho$ of the same conclusion with $|\rho|\le p(|\pi|)$, and $Q\le_p P$ ($P$ _p-simulates_ $Q$) if such $P$-proofs are computable from $\pi$ by a polynomial-time translator preserving conclusions.

For each finite proof alphabet $\Gamma$, the object consists of the following three classes of systems for $e$, together with the hard-sequence predicate below:

- $P$ is _optimal_ (Pudlák: _length-optimal_) if $Q\le P$ for every propositional proof system $Q$, over every finite proof alphabet and every canonical bitstring encoding of its symbols.
- $P$ is _p-optimal_ if $Q\le_p P$ for every such propositional proof system $Q$.
- $P$ is _polynomially bounded_ if there is one polynomial $p$ with natural coefficients such that every encoded tautology $\varphi$ has a $P$-proof of size at most $p(|\varphi|)$.

A sequence of encoded formulas $(\varphi_n)$ is _hard_ for $P$ if every $\varphi_n$ belongs to $\mathrm{TAUT}_e$, it is constructible in polynomial time from $1^n$, represented by $n$ copies of the Boolean symbol true, and there is no single polynomial $p$ with natural coefficients such that, for every $n$, some $P$-proof of $\varphi_n$ has size at most $p(|\varphi_n|)$.

## Expansion

A polynomially bounded system exists iff $\mathsf{NP}=\mathsf{coNP}$ ([Cook–Reckhow theorem](../../../propositional-logic/propositional-proof-complexity/cookreckhow-theorem.md)), so optimality is the weaker, "relative" version of the question that motivated proof complexity: if no optimal system exists, then no sequence of ever stronger systems can be capped by a single best one. Pudlák conjectures that no length-optimal system exists (Conjecture $\mathrm{CON}^N$) and that no p-optimal system exists (Conjecture $\mathrm{CON}$); these conjectures are equivalent to finite versions of Gödel's second incompleteness theorem about proofs of bounded consistency statements. Krajíček showed that the existence of a p-optimal system is equivalent to the existence of a time-optimal propositional proof search algorithm. A length-optimal system would make its canonical disjoint NP pair complete for disjoint NP pairs.

Statement prerequisites:

- [Cook–Reckhow propositional proof systems](../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)

## Sources

- Olaf Beyersdorff, "On the correspondence between arithmetic theories and propositional proof systems – a survey", *Mathematical Logic Quarterly* 55(2):116–137, 2009, doi:10.1002/malq.200710069 (Section 3: simulation $\le$, p-simulation $\le_p$, and optimal proof systems; Section 12: hard sequences of tautologies; numbering of the author's pre-review version deposited at White Rose Research Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>).
- Pavel Pudlák, "Incompleteness in the finite domain", *Bulletin of Symbolic Logic* 23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 5: polynomially bounded and length-optimal proof systems, Conjecture $\mathrm{CON}^N$ and Proposition 5.2; Section 6.1: Definition 9 (polynomial simulation and p-optimality) and Conjecture $\mathrm{CON}$).
- Jan Krajíček, "A proof complexity conjecture and the incompleteness theorem", *Journal of Symbolic Logic* 90(3):1206–1210, 2025 (published online 2023), doi:10.1017/jsl.2023.69, arXiv:2303.10637v2 (Section 3: the non-existence of a p-optimal system is equivalent to the non-existence of a time-optimal propositional proof search algorithm).
- Paul Beame and Toniann Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65, 1998; reprinted in *Current Trends in Theoretical Computer Science*, World Scientific, 2001; ECCC report TR98-067, <https://eccc.weizmann.ac.il/report/1998/067/> (Section 3.7: the open question whether an optimal proof system exists).
