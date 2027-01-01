# Dense-timed Petri nets and their computations

A *dense-timed Petri net* consists of finite sets $P$ of places and $T$ of transitions and two partial maps $\mathrm{In}$ and $\mathrm{Out}$ on $T \times P$. A value at $(t,p)$ labels an input arc from $p$ to $t$ or an output arc from $t$ to $p$, respectively. Each input or output label is a nonempty interval of nonnegative real ages. Its lower bound is a nonnegative integer and its upper bound is a nonnegative integer or $\infty$. With distinct bounds, each finite endpoint may be included or excluded. Equal bounds are allowed only for a closed singleton such as $[1,1]$.

A *marking* is a finite multiset of pairs $(p,x)$ with $p \in P$ and $x \in \mathbb R_{\ge 0}$. Each occurrence is a token of age $x$ at $p$. There are two kinds of step:

- A delay of any real duration $d>0$ adds $d$ to every age. The semantics is lazy: time may pass even if a transition is enabled.
- A transition $t$ is enabled when one can select one token from each input place $p$ with age in $\mathrm{In}(t,p)$. Firing $t$ removes the selected tokens and produces one token at each output place $q$, choosing its age in $\mathrm{Out}(t,q)$. Firing takes no time.

A marking is reachable from another if zero or more steps lead from the latter to the former. A *computation* is a finite or infinite sequence of steps from a marking. It may start with a delay, but between any two delays there must be a firing. Infinite computations must contain infinitely many firings; there is no requirement of infinitely many delays. Write $\Delta(\pi)$ for the sum of the delays of a computation $\pi$, including zero for an empty sum. An infinite computation is *zeno* if this sum is finite and *non-zeno* if it is infinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 1 (p. 2), Section 2 (intervals, p. 4; Definitions 2.1 and 2.2 and the firing and enabling conditions, pp. 4–5; computations, p. 6) and Section 7 (consumption criterion before Definition 7.1, p. 55).
