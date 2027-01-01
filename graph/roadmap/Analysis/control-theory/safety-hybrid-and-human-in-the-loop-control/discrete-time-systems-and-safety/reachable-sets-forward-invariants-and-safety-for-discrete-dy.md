# Reachable sets, forward invariants and safety for discrete dynamics

Let $(X, U, f)$ be a discrete system with initial set $I \subseteq X$ and unsafe set $B \subseteq X$. For each
input $u \in U$, the step relation is $x \xrightarrow{u} y$ when $u$ is admissible at $x$ and $y = f(x,u)$.
A finite run of length $k \in \mathbb{N}$ has $k$ steps and $k+1$ states. It may end at a state with no
admissible input.

## Expansion

1. **Reachability.** $\mathrm{Reach}_k(I)$ is the set of endpoints of runs from $I$ with an input word of length
   $k$. In particular $\mathrm{Reach}_0(I) = I$, and $\mathrm{Reach}(I) = \bigcup_{k \in \mathbb{N}} \mathrm{Reach}_k(I)$.
2. **Invariants and safety.** A set $S \subseteq X$ is forward invariant if $f(x,u) \in S$ for every $x \in S$
   and admissible $u$. The system is safe if $\mathrm{Reach}(I) \cap B = \emptyset$.
3. **Inductive invariant rule.** If $I \subseteq S$, $S$ is forward invariant and $S \cap B = \emptyset$, the system is safe.
4. **Bounded model checking.** Safety through horizon $k$ means $\mathrm{Reach}_j(I) \cap B = \emptyset$ for
   every $0 \le j \le k$. It is decidable when the state and input sets are finite, the finite data
   (including $I$, $B$ and the admissible inputs at each state) are effectively represented, and the
   transition map is computable.
5. **Undecidability at horizon one.** One-step safety need not be decidable for an infinite input set.
   One such family, indexed by a machine $M$ and an input word $w$, has $X = \{0,1\}$, $U = \mathbb{N}$,
   $I = \{0\}$ and $B = \{1\}$. Every input is admissible. The update is total and computable uniformly
   in $(M,w)$, but safety through horizon $1$ is undecidable as a predicate of $(M,w)$.
6. **Limits of bounded safety.** Safety through a given finite horizon need not imply unbounded safety.
7. **$k$-induction.** Suppose the system is safe through horizon $k$. Suppose also that in every run of
   $k+1$ states, from any starting state, if the first $k$ states avoid $B$ then the last state avoids $B$.
   Then the system is safe.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](discrete-time-dynamical-system.md)
- [A set as its membership predicate](../../../../SetTheory/sets-functions-relations/sets-and-their-boolean-algebra/a-set-as-its-membership-predicate.md)
- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Finite run](../../../../ComputerScience/process-calculi/labelled-transition-systems/finite-run.md)
- [Reachable From](../../../../ComputerScience/program-logics-and-verification/safety-verification/reachable-from.md)
- [Inductive From](../../../../ComputerScience/program-logics-and-verification/safety-verification/inductive-from.md)
- [Safety of a state property](../../../../ComputerScience/program-logics-and-verification/safety-verification/is-psafe.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Halting of a multi-stack machine on an input](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-halts-on.md)

## Proof depends on

- [Safety by inductive invariants](../../../../ComputerScience/program-logics-and-verification/safety-verification/safety-by-inductive-invariants.md)
- [Searching a computable list with a computable test is computable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [A run halts iff it reaches a configuration without successor](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/dom-eval-iff-exists-iterate.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Soundness of k-induction for reachable states](../../../../ComputerScience/process-calculi/k-induction-for-labelled-transition-systems/k-induction-can-reach.md)

## Sources

- Safety Verification of Hybrid Systems Using Barrier Certificates — S. Prajna, A. Jadbabaie, HSCC 2004. <https://web.mit.edu/~jadbabai/www/papers/hscc04_2.pdf> Background reference.
