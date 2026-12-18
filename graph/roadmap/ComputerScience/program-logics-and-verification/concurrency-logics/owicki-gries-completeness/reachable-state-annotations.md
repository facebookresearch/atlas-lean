# Reachable states at component control points

Fix a parallel program $S=[S_1\parallel\cdots\parallel S_n]$ with $n\ge 1$, original state space $\Sigma$, and precondition $p\subseteq\Sigma$. Use its [history instrumentation](history-instrumentation.md), with empty history code $e$ and extended state space $\mathbb N\times\Sigma$.

In component $S_i^\ast$ ($1\le i\le n$), take the entry to each occurrence of a subcommand outside atomic bodies as a control point, and include the exit of the component. The entry to a sequence is the entry to its first command. At a loop the test point includes returns from its body. A guarded atomic region has an entry before the guard, with no control point inside the region.

For a point $\ell$ of component $i$, let $r_{\ell,i}$ consist of the extended states $u$ for which some finite interleaving of the instrumented components, starting with all components at entry and state $(e,s)$ for some $s\in p$, reaches a configuration with state $u$ and component $i$ at $\ell$. Allow zero steps. Each step advances one component: a test selects the next command without changing the state, and an enabled atomic region executes its entire body in one step. A false guard blocks that region. At the exit, component $i$ has no command left, and the other components need not have finished.

The **reachability outline** $A_i$ puts $r_{\ell,i}$ at each such entry, using the loop test assertion as the invariant. Write $r_{0,i}$ for its first assertion and $r_{\mathrm{end},i}$ for the assertion at exit, which is its postcondition.

## Depends on

- [History instrumentation of parallel components](history-instrumentation.md)
- [Proof outlines and interference freedom](../proof-outlines-and-interference-freedom.md)
- [Component step](../component-step.md)
- [Parallel step](../parallel-step.md)
- [Reachable configurations](../reachable.md)
- [Initial configuration](../initial.md)

## Sources

- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §§2.2–2.3 and 3.2 (author copy, pp. 3–4 and 6), for control points and the reachable sets at fixed component count.
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), Acta Informatica 15 (1981), 219–232, §§3–4, pp. 222–224, for interleaving, the residual commands before and after a subcommand, and reachability at those positions.
- Earlier completeness construction cited by Prensa Nieto, §3.2: S. Owicki, "A consistent and complete deductive system for the verification of parallel programs", in *Proceedings of the Eighth Annual ACM Symposium on Theory of Computing (STOC '76)*, ACM, 1976, pp. 73–86, <https://doi.org/10.1145/800113.803634> (not read; unverified).
