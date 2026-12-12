# Soundness of alias-aware typestate abstract interpretation

The Base and Unique typestate verifiers of Fink, Yahav, Dor, Ramalingam, and Geay abstract reachable heap objects by sets of instance-keyed aliasing and typestate tuples, computing sound over-approximations of concrete reachable typestates that certify protocol safety conformance.

Let $T = (Q, q_0, \Sigma_{\mathrm{op}}, \delta, Q \setminus \{\mathrm{err}\}, \mathrm{err})$ be a [typestate automaton](typestate-automata-and-protocol-conformance.md) with sink error state $\mathrm{err}$ (Fink et al., Definition 3.1). Assume a sound global flow-insensitive may points-to analysis assigning each concrete allocated object $c$ an abstract *instance key* $o = \mathrm{key}(c)$ from a finite set $\mathrm{InstanceKeys}$ (Section 3.2.1).

Following Fink et al., Definitions 3.3–3.4, an *abstract object tuple* has the form

$$
\langle o,\; \mathrm{unique},\; \mathrm{typestate},\; \mathrm{AP}_{\mathrm{must}},\; \mathrm{May},\; \mathrm{AP}_{\mathrm{mustNot}} \rangle,
$$

where $o \in \mathrm{InstanceKeys}$, $\mathrm{unique} \in \{\mathrm{true}, \mathrm{false}\}$, $\mathrm{typestate} \in Q$, $\mathrm{AP}_{\mathrm{must}}$ and $\mathrm{AP}_{\mathrm{mustNot}}$ are sets of access paths that must (respectively must not) point to the represented object, and $\mathrm{May} \in \{\mathrm{true}, \mathrm{false}\}$ records whether additional access paths outside $\mathrm{AP}_{\mathrm{must}}$ may alias it. An abstract state is a set of abstract object tuples; it soundly represents a concrete state $\sigma$ when for every live concrete object $c$ in $\sigma$ with instance key $o$, the abstract state contains a tuple $\langle o, u, q, M, m, N \rangle$ such that $q$ is the concrete typestate of $c$, $u = \mathrm{true}$ only if $c$ is the sole live concrete object of key $o$, every path in $M$ points to $c$, no path in $N$ points to $c$, and $m = \mathrm{false}$ only if no access path outside $M$ points to $c$.

1. **Base verifier (Section 3.3):** propagates abstract object tuples using weak updates only across method calls, without maintaining strong-update uniqueness or must-alias refinement.
2. **Unique verifier (Section 4):** extends the Base verifier by tracking the per-tuple $\mathrm{unique}$ flag—initialized to $\mathrm{true}$ at allocation and cleared to $\mathrm{false}$ whenever a unique tuple reaches its allocation site again—together with a preliminary liveness analysis that removes tuples for unreachable objects, allowing a strong typestate update on a call `v.m()` when the global may points-to set of `v` is the singleton $\{o\}$ (non-null) and $o$'s tuple has $\mathrm{unique} = \mathrm{true}$; otherwise the update is weak.

**Theorem (Soundness of the Base and Unique typestate verifiers).** Under a sound global may points-to analysis and sound liveness information, both the Base verifier (Section 3.3) and the Unique verifier (Section 4) compute a sound over-approximation of the reachable concrete states under the soundness relation of Definitions 3.3–3.4. Consequently, if no reachable abstract state contains a tuple with $\mathrm{typestate} = \mathrm{err}$, then every concrete execution is safety-conformant to $T$.

## Depends on

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Least-fixpoint soundness of abstract interpretation](../../../programming-language-semantics/abstract-interpretation/abs-lfp-sound.md)

## Proof depends on

- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Least-fixpoint soundness of abstract interpretation](../../../programming-language-semantics/abstract-interpretation/abs-lfp-sound.md)

## Sources

- S. J. Fink, E. Yahav, N. Dor, G. Ramalingam, and E. Geay, "Effective typestate verification in the presence of aliasing", *ACM Transactions on Software Engineering and Methodology* 17(2):9, 2008, Sections 3–4 (Definitions 3.1, 3.3, 3.4, Section 3.3, and Section 4), <https://doi.org/10.1145/1348250.1348255>
