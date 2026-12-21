# Coefficient synthesis for threshold automata is undecidable

Threshold automata model fault-tolerant distributed algorithms whose transitions are guarded by comparisons of message counters with linear expressions in parameters such as the number of processes and faults. Choosing the integer coefficients of these guards so that a bad location can never be covered is undecidable, even for acyclic automata.

**Setting (Balasubramanian).** An *environment* $(\Pi, RC, N)$ has finitely many environment variables $\Pi$ over $\mathbb{N}$ (for example the numbers of processes and of faulty processes), a *resilience condition* $RC \subseteq \mathbb{N}^\Pi$ given by a linear formula, and a linear *number function* $N : RC \to \mathbb{N}$ giving the number of modeled processes. A *threshold automaton* has finitely many locations with nonempty initial ones, finitely many shared variables over $\mathbb{N}$, and rules $(\ell, \ell', \varphi, u)$ that move one process from $\ell$ to $\ell'$ when the conjunction $\varphi$ of *threshold guards* $b \cdot x \bowtie a_0 + a_1 p_1 + \dots + a_{|\Pi|} p_{|\Pi|}$ holds ($x$ a shared variable, $p_i \in \Pi$, $b \in \mathbb{N}_{>0}$, $a_i \in \mathbb{Z}$, $\bowtie \in \{<, \le, =, \ge, >\}$), and add $u \in \{0,1\}^{\text{shared}}$ to the shared variables. A configuration fixes parameters in $RC$, a shared-variable valuation and the number of processes in each location, summing to $N$ of the parameters; initial configurations have all processes in initial locations and all shared variables $0$. The automaton *can cover* a location if some run from an initial configuration puts a process there. A *sketch* threshold automaton allows some of the coefficients $b, a_0, \dots, a_{|\Pi|}$ to be integer indeterminates. The *coefficient synthesis problem* (against coverability) asks, given an environment, a sketch and a location $\ell$, whether some integer assignment to the indeterminates yields a threshold automaton that cannot cover $\ell$.

**Theorem (Balasubramanian).** The coefficient synthesis problem against coverability properties is undecidable, even for acyclic threshold automata. The same holds for the non-negative coefficient synthesis problem, in which the indeterminates take non-negative values.

The same paper revisits bounded coefficient synthesis, where the indeterminates range over a given interval and which is decidable, with new upper and lower bounds.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Coverability in a disjunction of threshold-automaton chains](threshold-matrix-coverability.md)
- [Reducing non-negative coefficient synthesis to integer coefficient synthesis](threshold-coefficient-sign-reduction.md)

## Expansion

The first reduction starts from validity of $\forall x\,\exists y\,\Phi(x,y)$ over $\mathbb N$, where $\Phi$ is a disjunction of conjunctions of atoms $x_j\mid y_k$ and atomic Presburger comparisons. The atom, chain, and matrix equivalences identify a fixed assignment to the coefficient indeterminates with a value of $x$, and a choice of parameters $t$ with a value of $y$. Once those automata are realized as instances of a single acyclic sketch, the matrix equivalence identifies falsity of the sentence with the existence of a non-negative assignment making the target uncoverable.

The undecidability of validity for this precise natural-number fragment still needs primary proof support: Section 3.1 cites Pérez and Raha’s one-counter synthesis work and describes the adaptations to natural numbers and variable-only divisibility. The first reduction also needs to justify how the expressions $f(s,t)$ and $g(s,t)$ are represented in the coefficient slots of a single sketch before substitution, and to account for empty disjunctions or conjunctions if allowed by the input syntax. The chain proof uses the local monotonicity of Proposition 3.9: with the relevant parameters and counter fixed and the gadget’s process counts and total population increased, the same local step can be taken and preserves the comparison. The second reduction is backed by the sign-check page: a negative coefficient enables a direct move to the target, while non-negative assignments leave only the unguarded entry to the original sketch.

## Sources

- A. R. Balasubramanian, "Coefficient Synthesis for Threshold Automata", Automated Technology for Verification and Analysis (ATVA 2022), Lecture Notes in Computer Science, pp. 125–139, 2022, <https://doi.org/10.1007/978-3-031-19135-0_9>; the definitions of Section 2 (environments, threshold automata, coverability and coefficient synthesis) and Theorem 3.1 and Theorem 3.12 (non-negative coefficients) of Section 3 ("Undecidability of Coefficient Synthesis"), and Section 4 on bounded coefficient synthesis of the extended version arXiv:2304.08917v3, read at <https://arxiv.org/abs/2304.08917v3>.
