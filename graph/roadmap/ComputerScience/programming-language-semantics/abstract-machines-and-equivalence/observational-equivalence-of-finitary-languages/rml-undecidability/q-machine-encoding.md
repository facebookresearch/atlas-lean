# Encoding Q-machine halting by a callback in finitary RML

Let $\mathcal Q$ be a Q-machine over a finite alphabet, with its initial state in the addition states and its Q-store initially empty. Appendix C.1 of Cotton-Barratt, Hopkins, Murawski and Ong constructs from its finite transition tables a closed finitary RML term $V_{\mathcal Q}$ of type

$$
 (\mathsf{unit}\to\mathsf{unit})\to(\mathsf{unit}\to\mathsf{unit}).
$$

Let $D=\lambda f.\,\Omega$, with $f:\mathsf{unit}\to\mathsf{unit}$ and $\Omega$ a diverging term of type $\mathsf{unit}\to\mathsf{unit}$. The encoding has the following property:

$$
 \mathcal Q\text{ has a halting run}\quad\Longleftrightarrow\quad V_{\mathcal Q}\not\cong D.
$$

Halting means that some run reaches a final state with **all** store entries accessed. Inequivalence means that some closing context of result type $\mathsf{unit}$ terminates on one of the two functions and not on the other.

## Depends on

- [Halting runs of Q-machines](q-machine-halting.md)
- [Observational equivalence in finitary RML](observational-equivalence.md)

## Proof depends on

- [Complete plays characterize RML observational equivalence](full-abstraction.md)

## Expansion

Separate the correspondence between ADD and FETCH steps and their blocks of moves from the finishing-phase property: a complete distinguishing play visits the ADD blocks from last to first and checks that every entry was accessed. Appendix C.1 describes these two parts of the encoding separately.

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 5, pp. 260–261 (reduction at the displayed type); [extended version, Appendix C.1, “Representing Q-machines,” Figures 9–10 and the final equivalence](https://arxiv.org/pdf/1501.04511v1).
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 6.1, Definition 32, for the Q-machine model with initial state in $Q_A$.
