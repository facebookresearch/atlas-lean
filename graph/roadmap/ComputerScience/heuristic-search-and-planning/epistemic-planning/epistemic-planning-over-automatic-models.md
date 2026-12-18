# Epistemic planning over automatic S5 models is undecidable with one public action

Only the initial state varies. It may be infinite, but the input describing it is finite.

**Theorem.** Fix $Ag=\{a,b\}$ and two propositions $H,p$. There exist a public action $F$ and a goal $\varphi=\hat C_{Ag}\psi$ for an epistemic formula $\psi$ such that the following restriction of the epistemic planning problem is undecidable:

- **Input:** an automatic presentation of a pointed S5 state $S$ over this vocabulary, with the coding convention for such presentations.
- **Question:** is there an integer $m\ge 0$ such that the product update of $S$ by $m$ copies of $F$ is defined and satisfies $\varphi$ at its actual world?

For $m=0$ the test is on $S$. The presentation includes a name for its actual world. No computable predicate on natural numbers gives the correct answer on every valid presentation code.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Automatic presentations of pointed S5 states](automatic-presentations-of-pointed-s5-states.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidable reachability on automatic infinite linear states](automatic-infinite-linear-state-reachability.md)

## Remarks

The source's claims beyond the statement above. Lê Cong, Pinchinat and Schwarzentruber (§1) recall that planning with public actions is decidable for finite initial states. In the automatic setting, their Corollary 4 (§5.2) uses two additional fixed public actions, a left shift and a right shift, to obtain undecidability with a fixed goal free of common knowledge.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, [doi:10.24963/ijcai.2018/664](https://doi.org/10.24963/ijcai.2018/664): §2, Definitions 1–4 (pp. 4781–4782), §4, Definition 7 and §4.3, Theorem 4 and Corollary 2 (p. 4784) for the problem and theorem; §1 (p. 4780) and §5.2, Corollary 4 (p. 4785) for the remarks.
- For the finite-state contrast, §1 of the IJCAI paper cites, among others, Filippos Kominis and Hector Geffner, [Beliefs in Multiagent Planning: From One Agent to Many](https://doi.org/10.1609/icaps.v25i1.13726), ICAPS 2015, pp. 147–155 (not read; unverified).
