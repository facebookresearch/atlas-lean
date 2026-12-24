# An incorrect zero test prevents synchronization

Let $\mathcal P=(Q,\Sigma,q_{\mathrm{in}},\ell_f,T)$ be a non-blocking rendez-vous protocol. Let $q_1,d,\ell_f$ be pairwise distinct states in $Q$, and suppose no transition has source $d$. Let $z\in\Sigma$ have exactly one receive transition in $T$, namely $(q_1,?z,d)$. Fix a send transition $(\ell,!z,\ell')\in T$ with $\ell,\ell'\in Q\setminus\{q_1,d\}$. In any finite execution ending with every process in $\ell_f$, if a step uses this send transition, its source configuration $C$ satisfies $C(q_1)=0$.

## Depends on

- [Rendez-vous protocols with non-blocking semantics](rendez-vous-protocols-non-blocking.md)

## Proof depends on

None.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", CONCUR 2023, doi:10.4230/LIPIcs.CONCUR.2023.7; arXiv:2307.04546v1, Section 6, proof of Theorem 6.1, Figures 14 and 17.
