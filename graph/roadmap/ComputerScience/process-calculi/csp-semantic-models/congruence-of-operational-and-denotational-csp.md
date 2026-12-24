# Congruence of the operational and denotational semantics of CSP

For a closed CSP term $P$ let $\Phi_T(P) = \mathrm{traces}(P)$, $\Phi_F(P) = (\mathrm{traces}(P), \mathrm{failures}(P))$ and $\Phi_N(P) = (\mathrm{failures}_\bot(P), \mathrm{divergences}(P))$, computed from the labelled transition system of the operational semantics. Then for every CSP term $P$ and every substitution $\xi$ of closed terms for its free process identifiers,

$$\Phi_T(\mathrm{subst}(P, \xi)) = S_T[\![P]\!]\xi^T \quad\text{and}\quad \Phi_F(\mathrm{subst}(P, \xi)) = S_F[\![P]\!]\xi^F,$$

where $S_T[\![P]\!]\rho$ and $S_F[\![P]\!]\rho$ are the values that the trace and stable failures clauses give $P$ when each free process identifier $p$ takes the value $\rho(p)$, and $\xi^T(p)=\Phi_T(\xi(p))$, $\xi^F(p)=\Phi_F(\xi(p))$ for each free process identifier $p$. For the failures-divergences semantics $S_N$, put $\xi^N(p)=\Phi_N(\xi(p))$. Then

$$
\Phi_N(\mathrm{subst}(P,\xi))=S_N[\![P]\!]\xi^N
$$

whenever the instantiated term $\mathrm{subst}(P, \xi)$ is finitely nondeterministic, that is, involves no hiding of an infinite set, no infinite-to-one renaming and no nondeterministic choice over an infinite set. In particular, for every closed term the operational and denotational semantics give the same value in the traces and stable failures models, and for every finitely nondeterministic closed term also in the failures-divergences model.

## Depends on

- [The operational semantics of CSP](csp-operational-semantics.md)
- [Traces, failures and divergences of a process](traces-failures-and-divergences-of-a-process.md)
- [Trace semantics of the CSP operators](trace-semantics-of-the-csp-operators.md)
- [Stable failures semantics of the CSP operators](stable-failures-semantics-of-the-csp-operators.md)
- [Failures-divergences semantics of the CSP operators](failures-divergences-semantics-of-the-csp-operators.md)
- [The traces model of CSP](the-traces-model.md)
- [The stable failures model of CSP](the-stable-failures-model.md)
- [The failures-divergences model of CSP](the-failures-divergences-model.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](konig-s-lemma-for-inverse-systems.md)

## Sources

- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997; revised edition 2005, author's online version, <https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf>, Section 9.4 ("Relations with operational semantics"): the abstraction functions $\Phi_T$, $\Phi_F$, $\Phi_N$, the statement of the congruence result for all $\xi$ and all terms, its proof for $\mathcal{T}$ by structural induction with the recursion case, and the remarks extending it to $\mathcal{F}$ and, for finitely nondeterministic CSP using König's lemma, to $\mathcal{N}$; Section 8.3.2, which defines finitely nondeterministic CSP as the processes involving no infinite hiding, infinite-to-one renaming or infinite nondeterministic choice.
