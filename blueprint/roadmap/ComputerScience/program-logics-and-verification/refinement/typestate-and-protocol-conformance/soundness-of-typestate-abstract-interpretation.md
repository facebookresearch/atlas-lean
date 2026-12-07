# Soundness of alias-aware typestate abstract interpretation

Lifting a finite typestate automaton to a finite-height abstract domain tracking possible typestate sets, uniqueness flags, and variable points-to sets per allocation site yields a sound, terminating static verifier for protocol safety conformance, allowing strong updates only on uniquely allocated must-pointed sites.

Let $T = (Q, q_0, \Sigma_{\mathrm{op}}, \delta, Q_{\mathrm{acc}}, q_{\mathrm{err}})$ be a [typestate automaton](typestate-automata-and-protocol-conformance.md), let $X$ be a finite set of program variables, and let $\mathcal{A}$ be a finite set of abstract allocation sites. A concrete state $\sigma = (O, \mathrm{site}, \mathrm{ts}, \mathrm{env})$ consists of a finite set of live objects $O$, a site tag $\mathrm{site} : O \to \mathcal{A}$, a typestate map $\mathrm{ts} : O \to Q$, and a variable environment $\mathrm{env} : X \to O \cup \{\mathrm{null}\}$. Concrete commands comprise allocation `x := new_k()` (creating fresh $o \notin O$ with $\mathrm{site}(o) = k$, $\mathrm{ts}(o) = q_0$, and $\mathrm{env}(x) = o$), pointer copy `x := y` ($\mathrm{env}(x) := \mathrm{env}(y)$), and operation call `x.m()` (when $\mathrm{env}(x) = o \in O$, updating $\mathrm{ts}(o) := \delta(\mathrm{ts}(o), m)$).

Define the *alias-aware typestate abstract domain* $D_T = (\mathcal{P}(Q) \times \{\mathrm{unique}, \mathrm{shared}\})^{\mathcal{A}} \times \mathcal{P}(\mathcal{A} \cup \{\mathrm{null}\})^X$ ordered componentwise by subset inclusion and $\mathrm{unique} < \mathrm{shared}$, where $\sigma \in \gamma(a, \mathrm{pts})$ iff:

1. for every $k \in \mathcal{A}$ with $a(k) = (S_k, u_k)$, every live object $o \in O$ with $\mathrm{site}(o) = k$ satisfies $\mathrm{ts}(o) \in S_k$, and if $u_k = \mathrm{unique}$ then $|\{o \in O \mid \mathrm{site}(o) = k\}| \le 1$;
2. for every $x \in X$, if $\mathrm{env}(x) = \mathrm{null}$ then $\mathrm{null} \in \mathrm{pts}(x)$, and if $\mathrm{env}(x) = o \in O$ then $\mathrm{site}(o) \in \mathrm{pts}(x)$.

Define abstract transfer functions on $(a, \mathrm{pts}) \in D_T$:

- **Allocation (`x := new_k()`):** set $\mathrm{pts}'(x) = \{k\}$, $S'_k = S_k \cup \{q_0\}$, and $u'_k = \mathrm{unique}$ if $S_k = \emptyset$ else $\mathrm{shared}$.
- **Pointer copy (`x := y`):** set $\mathrm{pts}'(x) = \mathrm{pts}(y)$.
- **Operation call (`x.m()`):** let $K = \mathrm{pts}(x) \cap \mathcal{A}$. If $K = \{k\}$, $\mathrm{null} \notin \mathrm{pts}(x)$, and $u_k = \mathrm{unique}$, perform a **strong update** $S'_k = \{\delta(q, m) \mid q \in S_k\}$; otherwise, for every $k \in K$, perform a **weak update** $S'_k = S_k \cup \{\delta(q, m) \mid q \in S_k\}$.

**Theorem.** The domain $D_T$ is a finite complete lattice of height at most $|\mathcal{A}|(|Q| + 1) + |X|(|\mathcal{A}| + 1)$ forming a [Galois connection](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) with the concrete collecting semantics. The allocation, copy, and operation-call abstract transfer functions are monotone and sound, [Kleene iteration terminates](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md) in finitely many steps without widening, and by [least-fixpoint soundness](../../../programming-language-semantics/abstract-interpretation/abs-lfp-sound.md), if $q_{\mathrm{err}} \notin S_k$ for all $k \in \mathcal{A}$ at every reachable abstract program point, then every concrete execution is safety-conformant to $T$.

## Depends on

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Least-fixpoint soundness of abstract interpretation](../../../programming-language-semantics/abstract-interpretation/abs-lfp-sound.md)
- [Sound, optimal and complete abstractions](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Least-fixpoint soundness of abstract interpretation](../../../programming-language-semantics/abstract-interpretation/abs-lfp-sound.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md)

## Sources

- S. J. Fink, E. Yahav, N. Dor, G. Ramalingam, and E. Geay, "Effective typestate verification in the presence of aliasing", *ACM Transactions on Software Engineering and Methodology* 17(2):9, 2008, Sections 3–4, <https://doi.org/10.1145/1348250.1348255>
- R. E. Strom and S. Yemini, "Typestate: A programming language concept for enhancing software reliability", *IEEE Transactions on Software Engineering* SE-12(1):157–171, 1986, <https://doi.org/10.1109/TSE.1986.6312929>
