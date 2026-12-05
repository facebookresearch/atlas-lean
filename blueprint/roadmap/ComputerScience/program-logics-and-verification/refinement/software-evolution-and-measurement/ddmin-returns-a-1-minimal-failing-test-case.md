# Delta debugging: ddmin returns a 1-minimal failing test case

Delta debugging repeatedly tests subsets and complements of a failure-inducing input. Its guarantee is local: the result still fails, and removing any single remaining change gives a **non-failing** outcome. That may mean *unresolved*, not *pass*.

**Setting.** Let $c_{\times}$ be a finite set of changes (for instance input characters or lines) and $\mathit{test} : 2^{c_\times} \to \{\times, \checkmark, ?\}$ a function (fail, pass, unresolved) with $\mathit{test}(\emptyset) = \checkmark$ and $\mathit{test}(c_\times) = \times$. A test case $c \subseteq c_\times$ is *1-minimal* when $\mathit{test}(c \setminus \{\delta\}) \neq \times$ for every $\delta \in c$.

**Algorithm.** $\mathit{ddmin}(c_\times) = \mathit{ddmin}_2(c_\times, 2)$, where $\mathit{ddmin}_2(c', n)$ returns $c'$ if $|c'| \le 1$, and otherwise splits $c'$ into $n$ pairwise disjoint non-empty parts $\Delta_1, \ldots, \Delta_n$ (of roughly equal size), with complements $\nabla_i = c' \setminus \Delta_i$, and returns

- $\mathit{ddmin}_2(\Delta_i, 2)$ if $\mathit{test}(\Delta_i) = \times$ for some $i$ (reduce to subset);
- else $\mathit{ddmin}_2(\nabla_i, \max(n - 1, 2))$ if $\mathit{test}(\nabla_i) = \times$ for some $i$ (reduce to complement);
- else $\mathit{ddmin}_2(c', \min(|c'|, 2n))$ if $n < |c'|$ (increase granularity);
- else $c'$ (done).

**Test contract and choices.** Changes are occurrence identifiers, not just their values: two equal characters at different positions can be deleted independently. Reconstruct an ordered input from the retained positions in their original order. The test is a total function of the retained set, so asking it about the same set twice cannot change its answer. A partition rule and a tie order can make the algorithm deterministic; the postcondition holds for any permitted partitions and any successful reduction within the indicated branch priority.

**Theorem.** $\mathit{ddmin}(c_\times)$ terminates and returns a set $c \subseteq c_\times$ with $\mathit{test}(c) = \times$ that is 1-minimal.

**Proof.** *Invariant:* every call $\mathit{ddmin}_2(c', n)$ has $c' \subseteq c_\times$, $\mathit{test}(c') = \times$, and $2 \le n \le |c'|$ whenever $|c'| \ge 2$. It holds initially (if $|c_\times| = 1$ the first call returns at once). Reducing to $\Delta_i$ or $\nabla_i$ keeps a failing subset; for $\nabla_i$ with $n \ge 3$, the other $n - 1$ parts are non-empty and disjoint, so $|\nabla_i| \ge n - 1 = \max(n - 1, 2)$; for $n = 2$ the new granularity $2$ is admissible whenever $|\nabla_i| \ge 2$. Increasing granularity keeps $n' = \min(|c'|, 2n) \le |c'|$.

*Termination:* the pair $(|c'|, |c'| - n)$ decreases lexicographically at every recursive call: reductions replace $c'$ by a proper subset (each part and each complement is proper because $n \ge 2$ parts are non-empty), and increasing granularity keeps $c'$ and strictly increases $n$.

*1-minimality:* the result is returned either when $|c'| \le 1$, where $c' \setminus \{\delta\} = \emptyset$ and $\mathit{test}(\emptyset) = \checkmark$; or in the "done" case, where $n \ge |c'|$, hence $n = |c'|$ by the invariant, so every part is a singleton $\{\delta_i\}$, the complements $\nabla_i = c' \setminus \{\delta_i\}$ range over all one-element removals, and none of them fails. $\square$

**Example.** With $c_\times = \{1, \ldots, 8\}$ and a failure that needs changes $1$, $7$ and $8$ together, ddmin returns $\{1, 7, 8\}$ after 19 distinct tests in the source's worked example.

**Unresolved is not pass.** Consider two changes $a,b$. Let the empty test pass, let each singleton be unresolved, and let $\{a,b\}$ fail. At granularity two, both parts and both complements are singletons, so neither branch reduces the input. The returned pair is 1-minimal although neither deletion passes. No assumption that failure is monotone under adding changes is used.

**Not a global minimum.** 1-minimality does not imply that no smaller failing subset exists: if $\mathit{test}(c) = \times$ exactly for $c \in \{\{1, 2\}, \{3\}, c_\times\}$ with $c_\times = \{1, 2, 3\}$, then $\{1, 2\}$ is 1-minimal while $\{3\}$ is smaller.

## Depends on

None.

## Proof depends on

None.

## Sources

- Andreas Zeller and Ralf Hildebrandt, "Simplifying and Isolating Failure-Inducing Input", *IEEE Transactions on Software Engineering* 28(2):183–200, February 2002, [source text](https://doi.org/10.1109/32.988498); authors' copy [source text](https://www.st.cs.uni-saarland.de/papers/tse2002/tse2002.pdf): Section II (changes, test cases, the function *test* with $\mathit{test}(\emptyset) = \checkmark$ and $\mathit{test}(c_\times) = \times$, Definitions 5–6, Corollary 7); Section III-A, Definitions 8–10 (global minimum, local minimum, $n$-minimal and 1-minimal test cases) and the remark that a test case with one change is minimal, author copy p. 4; Fig. 5 (the minimizing Delta Debugging algorithm, with its recursion invariant $\mathit{test}(c'_\times) = \times \wedge n \le |c'_\times|$), p. 5; Fig. 6 (worked example, result $\{1, 7, 8\}$ after 19 tests), pp. 5–6; Section III-C, Proposition 11 (ddmin minimizes), p. 6.
