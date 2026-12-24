# At most one witness can finish in a synchronizing execution

Let $\mathcal P=(Q,\Sigma,q_{\mathrm{in}},\ell_f,T)$ be a non-blocking rendez-vous protocol. Let $w',\ell_f,d$ be pairwise distinct states in $Q$, and fix $w\in\Sigma$. Suppose $(w',!w,\ell_f)\in T$ is the only transition out of $w'$, $(\ell_f,?w,d)\in T$ is both the only transition out of $\ell_f$ and the only receive transition for $w$, and no transition has source $d$. In any finite execution ending with every process in $\ell_f$, at most one step uses the send transition $(w',!w,\ell_f)$, and any such step has a source configuration $C$ with $C(\ell_f)=0$. The step bound is equivalent to saying that the initial count at $w'$ plus the total number of arrivals at $w'$ during the execution is at most one, counting both arrivals if a step moves two processes into $w'$.

## Depends on

- [Rendez-vous protocols with non-blocking semantics](rendez-vous-protocols-non-blocking.md)

## Proof depends on

None.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", CONCUR 2023, doi:10.4230/LIPIcs.CONCUR.2023.7; arXiv:2307.04546v1, Section 6, proof of Theorem 6.1, Figure 14.
