# A uniform proof outline from concrete reachability outlines

Let $\{P(n)\}\ B(n)\ \{Q(n)\}$ be a valid parameterized triple for $B(n)=\Vert_{i=1}^n S(i,n)$ with state space $\Sigma$. Use the history instrumentation of the concrete block at each size. Write $S^\ast(i,n)$ for the instrumented component and $e$ for the empty history code. An extended state is $(h,s)\in\mathbb N\times\Sigma$, where the fresh variable $z$ has value $h$ and $s$ is the original state. Read $P(n)$ and $Q(n)$ on $s$ alone.

Use finite sequence coding and append in the auxiliary assignments. The update appends to $z$ a record of the component index and the code of the original store just before each assignment outside an await and each await with body other than $\mathbf{skip}$. It is atomic with that action. Tests and waits with body $\mathbf{skip}$ add no record.

For each size $m\ge 1$, let $r^m_{\ell i}$ be the set of extended states reachable at position $\ell$ of component $i$ by interleaving the $m$ instrumented components from $(e,s)$ with $s\in P(m)$. Use $0$ for entry and $\mathrm{end}$ for component exit. Assume the concrete outlines with these assertions have the following properties at every $m$:

1. For $s\in P(m)$, the state $(e,s)$ belongs to every $r^m_{0i}$.
2. Each component outline is locally derivable.
3. The outlines satisfy the interference tests of the parallel rule for all distinct components.
4. If $(h,s)$ belongs to every $r^m_{\mathrm{end},i}$, then $s\in Q(m)$.

**Uniform outline theorem.** There is one parameterized outline $A$ for $S^\ast$ giving a derivation for all sizes. Its assertion at each position $\ell$ is the function

$$
r_\ell(i,n)=r^n_{\ell i},\qquad n\ge 1,\quad 1\le i\le n.
$$

With that outline the system derives

$$
\vdash_{\mathcal F}\{P(n)\}\quad z:=e;\ \Vert_{i=1}^n A(S^\ast(i,n))\quad\{Q(n)\}.
$$

## Depends on

- [Instantiation of a parameterized parallel program](parameterized-parallel-programs.md)
- [Validity of parameterized parallel triples](parameterized-triple-validity.md)
- [Proof outlines for parameterized components](parameterized-component-outlines.md)
- [Proof outlines and interference freedom](../proof-outlines-and-interference-freedom.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Reachability annotations give interference-free proof outlines](reachability-annotations-are-interference-free.md)
- [The parameterized Owicki–Gries rule](parameterized-parallel-rule.md)

## Proof depends on

- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §2.2, p. 3 (sequence codes and append), §3, p. 5 (conditions (a)–(d) and the initialized triple), §3.1, pp. 5–6 (history updates), §3.2, p. 6 (transfer from the concrete outlines by indexing the reachable sets). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
