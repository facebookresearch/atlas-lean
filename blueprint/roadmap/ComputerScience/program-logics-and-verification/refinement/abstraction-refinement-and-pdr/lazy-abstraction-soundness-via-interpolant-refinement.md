# Soundness and progress of lazy abstraction with interpolants

Strengthening an abstract reachability tree along a spurious error path from the root using an inductive sequence interpolant eliminates that path locally without global rebuilds, and any finite complete safe covering of uncovered vertices yields a sound inductive safety proof.

Let $(L, \ell_0, \ell_{\mathrm{err}}, E)$ be a control-flow graph with initial state condition $\phi_0$, edge transition formulas $\rho_e(x, x')$ for $e = (\ell, \ell') \in E$, and error condition $\psi_{\mathrm{err}}$ at $\ell_{\mathrm{err}}$. An *abstract reachability tree* (ART) is a rooted tree $(V, r, \to)$ whose vertices $v \in V$ carry a control location $\mathrm{loc}(v) \in L$ and a state formula $\psi(v)$, equipped with a covering relation $\preceq \subseteq V \times V$. A vertex $v \in V$ is *covered* if there exists a vertex $u$ that is either $v$ itself or a proper ancestor of $v$ in $(V, r, \to)$ with an outgoing covering arc $u \preceq w$ for some $w \in V$; otherwise $v$ is *uncovered*. The ART is *well-labeled* if:

1. $\mathrm{loc}(r) = \ell_0$ and $\phi_0 \models \psi(r)$;
2. for every tree edge $v \xrightarrow{e} v'$ with $e = (\mathrm{loc}(v), \mathrm{loc}(v')) \in E$, $\psi(v)(x) \land \rho_e(x, x') \models \psi(v')(x')$;
3. for every covering arc $v \preceq w$, $\mathrm{loc}(v) = \mathrm{loc}(w)$, $\psi(v) \models \psi(w)$, and $w$ is **uncovered** (in particular, no covering arc can target a covered vertex, which excludes both ancestor–descendant and sibling covering cycles).

A well-labeled ART is *safe* if $\psi(v) \land \psi_{\mathrm{err}} \models \bot$ for every uncovered vertex $v$ with $\mathrm{loc}(v) = \ell_{\mathrm{err}}$, and *complete* if every uncovered vertex $v$ has a tree child $v'$ for every outgoing edge $e = (\mathrm{loc}(v), \ell') \in E$.

**Theorem.**

1. **Progress (local spurious-path elimination).** If a tree path $v_0 \xrightarrow{e_1} v_1 \cdots \xrightarrow{e_n} v_n$ starting at the root $v_0 = r$ reaches $\mathrm{loc}(v_n) = \ell_{\mathrm{err}}$ and is concretely infeasible, and $(\hat\phi_0, \dots, \hat\phi_n)$ is an [inductive sequence interpolant](inductive-sequence-interpolants-for-paths.md) for $(\phi_0, \rho_{e_1}, \dots, \rho_{e_n}, \psi_{\mathrm{err}})$, then replacing $\psi(v_i)$ by $\psi(v_i) \land \hat\phi_i$ for $0 \le i \le n$ and removing any covering arcs $u \preceq v_i$ whose implication $\psi(u) \models \psi(v_i)$ no longer holds preserves well-labeling and forces $\psi(v_n) \land \psi_{\mathrm{err}} \models \bot$, eliminating the spurious path locally.
2. **Soundness.** If a finite well-labeled ART is safe and complete, then the finite location-indexed disjunction $I_\ell = \bigvee\{\psi(v) \mid \mathrm{loc}(v) = \ell,\; v \text{ is uncovered}\}$ is a safe [inductive invariant](../../safety-verification/safety-by-inductive-invariants.md), so no concrete execution reaches $(\ell_{\mathrm{err}}, \psi_{\mathrm{err}})$.

**Proof sketch of soundness.** In any well-labeled ART, the root $r$ is necessarily uncovered (if $r \preceq w$, then $w$ is $r$ or a descendant of $r$ and hence covered, contradicting condition 3), so initiation holds immediately: $\phi_0 \models \psi(r) \models I_{\ell_0}$. For inductiveness, any uncovered $v$ at $\ell$ has a child $v'$ for every outgoing edge $e = (\ell, \ell')$ with $\psi(v) \land \rho_e \models \psi(v')$; since $v$ is uncovered, $v'$ has no covered proper ancestor, so either $v'$ is uncovered ($\psi(v') \models I_{\ell'}$) or $v' \preceq w$ for an uncovered $w$ at $\ell'$ ($\psi(v') \models \psi(w) \models I_{\ell'}$). Safety follows directly from $\psi(v) \land \psi_{\mathrm{err}} \models \bot$ on every uncovered $v$ at $\ell_{\mathrm{err}}$.

## Depends on

- [Inductive sequence interpolants for infeasible paths](inductive-sequence-interpolants-for-paths.md)
- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)
- [Counterexample-guided abstraction refinement](../../safety-verification/counterexample-guided-abstraction-refinement.md)

## Proof depends on

- [Inductive sequence interpolants for infeasible paths](inductive-sequence-interpolants-for-paths.md)
- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)
- [Interpolants of bounded model checking refutations over-approximate images](../../safety-verification/interpolants-of-bounded-model-checking.md)

## Sources

- T. A. Henzinger, R. Jhala, R. Majumdar, and K. L. McMillan, "Abstractions from proofs", *Proceedings of the 31st ACM POPL*, 2004, pp. 232–244, Section 3, <https://doi.org/10.1145/964001.964021>
- K. L. McMillan, "Lazy abstraction with interpolants", *CAV 2006*, LNCS 4144, Springer, 2006, pp. 123–136, Section 3, <https://doi.org/10.1007/11817963_14>
