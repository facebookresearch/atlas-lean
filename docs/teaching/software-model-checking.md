# Software model checking: can a queued job wait forever?

A job has been submitted. One run finishes on the next step; another waits once and then finishes. What would it take to conclude that **every** run finishes? In this upper-division verification course, keep the same invented job on the board as the question changes from reachability to inevitability to fair inevitability.

**Before starting:** know sets, directed graphs and induction on the length of a finite sequence. No solver or proof assistant is needed. The [Oxford Computer-Aided Formal Verification syllabus](https://www.cs.ox.ac.uk/teaching/courses/2026-2027/computeraidedverification/) sets the scope: transition systems, linear and branching time, witnesses, bounds and abstraction. [CMU 15-414, Lecture 22](https://www.cs.cmu.edu/~15414/s23/s22/s21/s20/lectures/22-ctl-checking.pdf) supplies the fixed-point calculation. The job below is an example for this course, not a printer specification.

## 1. Execute one instruction; then forget a variable

The program stores a phase and a natural number `waits`. Start at `(idle, 0)`. Each row below is one atomic step. At `queued`, both rows are enabled; there is no priority and no random choice rule.

| Before | Action | After |
|---|---|---|
| `(idle, 0)` | submit | `(queued, 0)` |
| `(queued, n)` | wait | `(queued, n + 1)` |
| `(queued, n)` | finish | `(done, n)` |
| `(done, n)` | rest | `(done, n)` |

Erase `waits`: the abstraction sends `(phase, n)` to `phase`. It gives exactly the four edges `idle → queued`, `queued → queued`, `queued → done`, `done → done`. The initial state is `idle`. The only atomic proposition is *done*: its label set is empty at `idle` and `queued`, and is `{done}` at `done`. **Finish is an edge action; done is a state observation.** The final self-loop lets us read a completed execution as an infinite path without inventing another job.

Trace `submit, wait, finish` in both descriptions. Every concrete step projects to the corresponding edge. Conversely, every abstract path starting at `idle` lifts to a concrete execution: count the waits, and keep the count unchanged after finishing. Here erasing the counter loses no possible sequence of phases. Compare [Kripke structures with initial states](../../blueprint/roadmap/Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md) with [Biere et al., §3, Definition 1](https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf).

## 2. Prove a safety property before asking for progress

In the concrete program, **if the phase is idle, the wait count is zero**. This excludes `(idle, 1)` even though it is a well-typed pair. The initial pair satisfies the assertion. Submit leaves `idle`; wait, finish and rest never enter it. Induction on the number of steps therefore proves the assertion on *all reachable pairs*, not merely on the pairs seen in a few executions. After abstraction we cannot even ask for the wait count. We can still check the safety property “once done, always done”: the only successor of `done` is `done`.

Read [the IMP countdown, obligations 1–5](imp-invariants.md#obligations-in-order). Its invariant says what stays true; its decreasing variant explains termination. Our invariant is compatible with waiting forever. As a check, list the phases reachable in at most zero, one and two steps: `{idle}`, `{idle, queued}`, then all three. Closure under successors now proves there are no other reachable phases. It does **not** say that each path visits every reachable phase.

## 3. Put the path quantifier in the right place

Read [LTL eventually on a word](../../blueprint/roadmap/Logic/temporal-logic/linear-temporal-logic/eventually-iff.md) and [CTL eventually as reachability](../../blueprint/roadmap/Logic/temporal-logic/computation-tree-logic/exists-finally-iff-reachable.md). On **one** infinite sequence of state labels, `F done` means that some position, possibly the current one, is labeled done. It is true on the sequence produced by finishing immediately, false on one produced by waiting forever. Saying a system satisfies this LTL property normally quantifies over **all** its initialized paths; it is not enough to exhibit the first sequence.

CTL evaluates a formula at a **state**. `EF done` asks whether **some** path from that state eventually sees done. `AF done` changes *some* to *every*. A branching question such as `AG EF done` asks at every reachable state whether a finishing continuation is still available, even if the path taken never uses it. Predict which of `AG EF done` and `AF done` holds at `idle`, then explain why the predictions can differ.

## 4. Capstone: label the graph, not a sample of paths

Use the [worked print-job calculation on the serial AF duality page](../../blueprint/roadmap/Logic/temporal-logic/computation-tree-logic/forall-finally-iff-not-exists-globally-n.md#worked-example-the-print-job). Start with the states labeled done. In one column add predecessors with **some** successor already in the column; in the other require **all** successors. Explain each inclusion and stop only when the set no longer changes. As a second derivation, start from all states and keep a non-done state only if it has a successor still in the set. The states that survive form `EG not done`; take their complement to recover `AF done`.

The answers are `EF done = {idle, queued, done}` and `AF done = {done}`. Hence `AG EF done` holds at `idle`, but `AF done` does not. The infinite path `queued → queued → ⋯` witnesses the difference. This is an unbounded conclusion about the graph: the [least fixed point for EF](../../blueprint/roadmap/Logic/temporal-logic/computation-tree-logic/exists-finally-eq-lfp.md) and [greatest fixed point for EG](../../blueprint/roadmap/Logic/temporal-logic/computation-tree-logic/exists-globally-eq-gfp.md) characterize all paths relevant to those questions. See [CMU Lecture 22, §§2–2.1, Theorems 1 and 3](https://www.cs.cmu.edu/~15414/s23/s22/s21/s20/lectures/22-ctl-checking.pdf#page=2) for why the iterations start at opposite ends.

**What does a bound buy?** With a one-step bound from `idle` no prefix reaches done; with two steps one does. Two steps suffice for *reachability in this graph*, because the reachable set has closed, not because two successful tests would suffice. A finite prefix of waits can still be extended by finish. What refutes `AF done` is the extra fact that the wait edge returns to the same abstract state and can be repeated forever. A bounded search can find such a finite description of an infinite counterexample; failing to find one at a chosen depth is not an unbounded proof without a completeness argument. See [Biere et al., §3, Fig. 2 and Definition 4](https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf) and the [Blueprint article on reachability thresholds](../../blueprint/roadmap/ComputerScience/program-logics-and-verification/safety-verification/completeness-thresholds-for-bounded-model.md).

## 5. Change the path assumption, not the edges

Impose **weak fairness of finish alone**. On an infinite execution, for every position $i$, if finish is enabled at every position from $i$ onward, there must be a finish step at some position $j\ge i$. A step at $j$ is the edge from position $j$ to $j+1$. This does not require an intermittently enabled action to run; it gives no deadline. See Lamport, [*Specifying Systems*, §8.4, equations (8.7)–(8.9)](https://lamport.azurewebsites.net/tla/book-02-02-28.pdf), and Katoen, [“Semantics of Fair CTL,” slide 29](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf).

Re-evaluate **only over fair paths**. An infinite suffix at `queued` keeps finish enabled and never takes it, so it is unfair. After any *finite* number of waits, a path can finish and rest forever; this is fair because finish is disabled after that step. From `idle` submission is forced; at `done` the goal already holds. Each state starts a fair path, and the fair satisfaction set of `AF done` is **all three states**. No edge was deleted: deleting the wait edge would wrongly give a one-step deadline at `queued`. On this graph alone, fair paths are exactly those visiting `{done}` infinitely often, since done is absorbing. This connects action fairness here to the [state-set treatment of fair CTL](../../blueprint/roadmap/Logic/temporal-logic/model-checking-algorithms/fair-ctl-model-checking.md); the two conditions are not interchangeable on arbitrary graphs.

## 6. Keep the picture; change what its loop means

Now let submit choose any finite natural number `remaining`. At `queued`, when `remaining > 0` the *only* step decrements it and stays queued; when it is zero the *only* step finishes. `done` still rests forever. Erase `remaining` and take the union of all possible edges between phases. You get the **same three-state graph** and labels: a positive count witnesses the self-loop and zero witnesses the exit. But no single concrete run can traverse that loop forever. After submission with count $n$, exactly $n$ decrements and one finish step reach done. There is no deadline uniform in $n$.

The abstract counterexample in this version is **spurious**: each edge has a witness, but the infinitely many witnesses cannot be joined into one concrete run. Unlike the first program, the converse path-lifting argument fails. To transfer a universal liveness proof, account for every concrete infinite path and preserve the observed labels. If the proof quantifies only over fair abstract paths, also justify that every relevant concrete path projects to a fair one. Here the decreasing count gives a concrete proof without a scheduling assumption; in the first program no such decrease exists. [CMU 15-414, Lecture 23, §§4–4.1](https://www.cs.cmu.edu/~15414/s21/s20/lectures/23-symbolic-abstract.pdf#page=6) explains the overapproximation and why an abstract path need not have a concrete counterpart.

**Exit question.** A hundred successful runs of the original program are compatible with both scheduling assumptions. Which observation proves `EF done`, and what extra argument would be needed for `AF done`? One run that reaches done supplies the existential witness. No collection of successful samples rules out the infinite wait path; the universal claim requires a justified fairness assumption or a change to the program.

**What is proved where?** The [CTL checker correctness theorem](../../blueprint/roadmap/Logic/temporal-logic/model-checking-for-computation-tree-logic/mem-sat.md) and the linked EF/EG fixed-point identities have Lean proofs. The fair-CTL survey is a planned article; its [infinitely-often predicate](../../blueprint/roadmap/Logic/temporal-logic/model-checking-algorithms/visits-infinitely-often.md) has a Lean definition. The two print programs, their hand calculations, and the fairness assumption are teaching examples, not Lean proofs or observations about a real device.
