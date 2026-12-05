# The busy build system is correct on acyclic applicative task descriptions

The simplest build system, *busy*, recomputes every dependency it meets, recursively, and writes each result into the store. It does redundant work, so it is not minimal, but it is correct whenever the task description has no cycles among the keys the target needs.

**The busy build system.** For applicative tasks, write the task of a non-input key $k$ as a key list $[k_1, \ldots, k_m]$ with combining function $f_k$. Define $\mathrm{fetch}(k)$, acting on a current store $s$: if $k$ is an input, return $s(k)$ and leave $s$ unchanged; otherwise run $\mathrm{fetch}(k_1), \ldots, \mathrm{fetch}(k_m)$ in order, each on the store left by the previous one, obtaining $v_1, \ldots, v_m$; set $v = f_k(v_1, \ldots, v_m)$, update the store at $k$ to $v$, and return $v$. Then $\mathrm{busy}(\mathit{tasks}, \mathit{key}, \mathit{store})$ is the store left by $\mathrm{fetch}(\mathit{key})$ started on $\mathit{store}$.

**Theorem.** Suppose the set of keys reachable from $\mathit{key}$ is finite and the dependency relation restricted to it is acyclic. Then $\mathrm{busy}(\mathit{tasks}, \mathit{key}, \mathit{store})$ terminates and is a correct result. One recursion measure is the length of a longest dependency path **starting** at the key being fetched. Every recursive fetch has smaller measure, since its path can be prefixed by the edge from its caller. A task with an empty dependency list makes no recursive fetch and evaluates its combining function on the empty tuple.

**Proof.** On the reachable keys the dependency relation is acyclic and finite, so it is well founded; define the *true value* $\mathrm{val}(k) = \mathit{store}(k)$ for a reachable input and $\mathrm{val}(k) = f_k(\mathrm{val}(k_1), \ldots, \mathrm{val}(k_m))$ for a reachable non-input. By well-founded induction on $k$ show: for every store $s$ that agrees with $\mathit{store}$ on inputs, $\mathrm{fetch}(k)$ started on $s$ terminates, returns $\mathrm{val}(k)$, writes only reachable non-input keys, writes $\mathrm{val}(k')$ whenever it writes a key $k'$, writes $k$ itself if $k$ is a non-input, and leaves a store that again agrees with $\mathit{store}$ on inputs. For an input this is immediate. For a non-input, apply the hypothesis to $k_1, \ldots, k_m$ in turn (each call starts on a store agreeing with $\mathit{store}$ on inputs), so the values fetched are $\mathrm{val}(k_i)$ and the final write at $k$ is $f_k(\mathrm{val}(k_1), \ldots) = \mathrm{val}(k)$.

Applying this to $\mathit{key}$: inputs are never written, which is condition 1. Every reachable non-input $k$ is fetched during the build (by induction along a dependency path from $\mathit{key}$), so it is written, and every write puts $\mathrm{val}(k)$; hence $\mathit{result}(k) = \mathrm{val}(k)$ for $k \in O$ and $\mathit{result}(k) = \mathit{store}(k) = \mathrm{val}(k)$ for $k \in I$. Therefore

$$
\mathrm{compute}(\mathit{tasks}(k), \mathit{result}) = f_k(\mathit{result}(k_1), \ldots, \mathit{result}(k_m)) = f_k(\mathrm{val}(k_1), \ldots) = \mathrm{val}(k) = \mathit{result}(k),
$$

which is condition 2. $\square$

**Not minimal.** With the task $B2 = B1 + B1$ instead of $2 \cdot B1$, busy fetches $B1$ twice and recomputes its task each time; and it rebuilds everything on every run, whether inputs changed or not.

**The hypothesis matters.** With the cyclic description $B1 = B2 + 1$, $B2 = B1$, busy does not terminate on target $B1$, and no store is a correct result, since condition 2 would require $\mathit{result}(B1) = \mathit{result}(B1) + 1$ over the integers.

## Depends on

- [Correctness of a build system](correct-build-system.md)

## Proof depends on

- [Correctness of a build system](correct-build-system.md)

## Sources

- Andrey Mokhov, Neil Mitchell and Simon Peyton Jones, "Build systems à la carte: Theory and practice", *Journal of Functional Programming* 30, e11, 2020, [source text](https://doi.org/10.1017/S0956796820000088) (open access; extended version of the ICFP 2018 paper "Build Systems à la Carte", PACMPL 2(ICFP), article 79): Section 3.3, "The build abstraction": the definition of `busy` and the statement "Given an acyclic task description, the busy build system terminates with a correct result, but it is not a minimal build system", with the `B1 + B1` example, pp. 11–12; Section 3.6, correctness definition, pp. 15–16. The proof is written out here.
