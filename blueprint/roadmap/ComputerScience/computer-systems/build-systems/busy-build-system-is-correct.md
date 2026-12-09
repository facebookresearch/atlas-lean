# The busy build system is correct on acyclic applicative task descriptions

The simplest build system, *busy*, recomputes every dependency it meets, recursively, and writes each result into the store. It does redundant work, so it is not minimal, but it is correct whenever the task description has no cycles among the keys the target needs.

**The busy build system.** For applicative tasks, write the task of a non-input key $k$ as a key list $[k_1, \ldots, k_m]$ with combining function $f_k$. Define $\mathrm{fetch}(k)$, acting on a current store $s$: if $k$ is an input, return $s(k)$ and leave $s$ unchanged; otherwise run $\mathrm{fetch}(k_1), \ldots, \mathrm{fetch}(k_m)$ in order, each on the store left by the previous one, obtaining $v_1, \ldots, v_m$; set $v = f_k(v_1, \ldots, v_m)$, update the store at $k$ to $v$, and return $v$. Then $\mathrm{busy}(\mathit{tasks}, \mathit{key}, \mathit{store})$ is the store left by $\mathrm{fetch}(\mathit{key})$ started on $\mathit{store}$.

**Theorem.** Suppose the set of keys reachable from $\mathit{key}$ is finite and the dependency relation restricted to it is acyclic. Then $\mathrm{busy}(\mathit{tasks}, \mathit{key}, \mathit{store})$ terminates and is a correct result.

**Not minimal.** With the task $B2 = B1 + B1$ instead of $2 \cdot B1$, busy fetches $B1$ twice and recomputes its task each time; and it rebuilds everything on every run, whether inputs changed or not. The source also notes that busy loops on a cyclic task description (Section 3.6, p. 16).

## Depends on

- [Correctness of a build system](correct-build-system.md)

## Proof depends on

- [Correctness of a build system](correct-build-system.md)

## Sources

- Andrey Mokhov, Neil Mitchell and Simon Peyton Jones, "Build systems à la carte: Theory and practice", *Journal of Functional Programming* 30, e11, 2020, [source text](https://doi.org/10.1017/S0956796820000088) (open access; extended version of the ICFP 2018 paper "Build Systems à la Carte", PACMPL 2(ICFP), article 79): Section 3.3, "The build abstraction": the definition of `busy` and the statement "Given an acyclic task description, the busy build system terminates with a correct result, but it is not a minimal build system", with the `B1 + B1` example, pp. 11–12; Section 3.6, correctness definition and the remark that busy loops on cyclic task descriptions, pp. 15–16.
