# Correctness of a build system

A build system brings a store of keys and values up to date with respect to a task description, as a spreadsheet recalculates its cells or a make tool rebuilds files. Mokhov, Mitchell and Peyton Jones state precisely what "up to date" means: after the build, inputs are untouched and every non-input key that the target depends on holds exactly the value its task computes from the final store.

**Stores and tasks.** Fix a set $K$ of keys and a set $V$ of values. A *store* is a total function $s : K \to V$ (a build system may keep extra persistent information beside it, which plays no role here). A *task* computes one value by fetching the values of other keys; in the monadic model it is a well-founded tree that either returns a value $v \in V$ or fetches a key $k$ and continues with a task depending on the fetched value. An *applicative* task fetches a fixed list of keys $[k_1, \ldots, k_m]$ and combines their values by a function $f : V^m \to V$; its dependencies are known statically. A *task description* assigns a task to some keys; keys with no task are *inputs*. For a task $t$ and store $s$, $\mathrm{compute}(t, s)$ is the value obtained by running $t$ with every fetch of $k$ answered by $s(k)$, without updating anything.

The *direct dependencies* of a non-input key $k$ in a store $s$ are the keys fetched while computing its task using that fixed store. Write $k\to_s j$ for such a fetch of $j$; inputs have no outgoing edges. The reachable set from a target $t$ is the least set containing $t$ and closed under these edges (equivalently, paths of length **zero or more** starting at $t$). Let $I$ and $O$ be its input and non-input keys, respectively. Thus even a target with a constant, dependency-free task belongs to $O$ and must be checked. If the target is an input then $I=\{t\}$ and $O=\emptyset$. Repeated fetches count once for reachability but remain separate arguments when the task computes its value.

**Definition.** A *build system* maps a task description, a target key and a store to a new store. Let $\mathit{result}$ be the store a build system returns for task description $\mathit{tasks}$, target $\mathit{key}$ and initial store $\mathit{store}$. To make reachability explicit for dynamic tasks, this formulation takes $I$ and $O$ from the dependencies computed in the resulting store. For applicative tasks the dependency lists do not depend on the store. The result is *correct* when

1. $\mathit{result}(k) = \mathit{store}(k)$ for every $k \in I$ (no input was corrupted), and
2. $$
    \mathit{result}(k) = \mathrm{compute}(\mathit{tasks}(k), \mathit{result})
    $$

    for every $k \in O$ (the result is consistent with the tasks).

A build system is *correct* when it produces a correct result for every task description, target key and store. The source states that all build systems it studies are correct only for acyclic task descriptions.

**Example.** Keys $A1, A2, B1, B2$ with tasks $B1 = A1 + A2$ and $B2 = 2 \cdot B1$, inputs $A1, A2$. From the store with $A1 = 10$ and every other key $20$, target $B2$: the store with $B1 = 30$, $B2 = 60$ and unchanged inputs is a correct result. The store with $B1 = 30$ and $B2 = 40$ (as produced by building $B2$ before $B1$) is not, since $\mathrm{compute}(\mathit{tasks}(B2), \mathit{result}) = 60 \neq 40$.

**Minimality.** The same paper calls a build system *minimal* when it executes tasks at most once per build, and only if they transitively depend on inputs that changed since the previous build; correctness and minimality are independent requirements.

## Depends on

None.

## Proof depends on

None.

## Sources

- Andrey Mokhov, Neil Mitchell and Simon Peyton Jones, "Build systems à la carte: Theory and practice", *Journal of Functional Programming* 30, e11, 2020, [source text](https://doi.org/10.1017/S0956796820000088) (open access; extended version of the ICFP 2018 paper "Build Systems à la Carte", PACMPL 2(ICFP), article 79): Section 2.1, Definition (Minimality), p. 4; Section 3.1, "Common vocabulary for build systems", p. 9; Section 3.2, "The task abstraction" (types `Task` and `Tasks`, inputs as keys with no task), pp. 9–10; Section 3.4 (applicative tasks have static dependencies, monadic tasks dynamic ones), pp. 13–14; Section 3.6, "Correctness of a build system" (the function `compute`, the sets $I$ and $O$, the two conditions, and the acyclicity remark), pp. 15–16; the spreadsheet example `sprsh1`, pp. 10 and 12.
