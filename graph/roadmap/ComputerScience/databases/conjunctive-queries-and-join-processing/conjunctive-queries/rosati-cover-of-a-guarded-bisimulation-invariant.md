# Rosati cover of a guarded bisimulation invariant

Let $I$ be a finite [guarded bisimulation invariant](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) over a finite relational signature $\tau$ of width $w > 1$, with vertices $e \in I$ of arity $|[e]|$ labeled by guarded atomic types $\tau_e$ (writing $[e] = \{1, \dots, |[e]|\}$) and edges $\rho = (d, [\rho], e)$ labeled by nonempty partial injections $[\rho] : [d] \rightharpoonup [e]$. Fix integers $m \ge N \ge 2$.

- **Terms and superscripts.** Associate a constant symbol $c^j_{e, i}$ to each $e \in I$, $i \in [e]$ and $0 \le j < w^{m+2}$, and a function symbol $f^j_{\rho, i}$ of arity $|\mathrm{dom}[\rho]|$ to each edge $\rho = (d, [\rho], e)$ of $I$, each $i \in [e] \setminus \mathrm{img}[\rho]$ and each $0 \le j < w^{m+2}$. For a term $t$, let $J(t)$ be the set of superscripts $j$ occurring on any constant or function symbol in $t$, extended to tuples by taking unions.
- **Depth truncation.** For each $\kappa \ge 0$, define the truncation $t / \kappa$ recursively by

    $$
    c^j_{e, i} / \kappa = c^j_{e, i}, \qquad f^j_{\rho, i}(\bar t) / 0 = c^j_{e, i} \quad (\rho = (d, [\rho], e)), \qquad f^j_{\rho, i}(\bar t) / (\kappa + 1) = f^j_{\rho, i}(\bar t / \kappa),
    $$

    extended componentwise to tuples and sets of terms.
- **Guarded tuples and hyperedges at height $r$.** Define the sets $K^r_N(e)$ for $e \in I$ and $r \ge 0$ by simultaneous recursion:

    $$
    K^0_N(e) = \{c^j_e : 0 \le j < w^{m+2}\}, \qquad c^j_e = (c^j_{e, 1}, \dots, c^j_{e, |[e]|}),
    $$

    and

    $$
    K^{r+1}_N(e) = \{\rho^j(\bar s|_{\mathrm{dom}[\rho]}) : \bar s \in K^r_N(d),\ \rho = (d, [\rho], e),\ 0 \le j < w^{m+2},\ j \notin J(\bar s|_{\mathrm{dom}[\rho]})\},
    $$

    where for $\bar t = \bar s|_{\mathrm{dom}[\rho]}$, $\rho^j(\bar t) = (u_1, \dots, u_{|[e]|})$ is given by $u_i = s_\ell$ if $(\ell, i) \in [\rho]$ and $u_i = f^j_{\rho, i}(\bar t / (N - 1))$ if $i \notin \mathrm{img}[\rho]$. Set $H^r_N(e) = \{\{\bar t\} : \bar t \in K^r_N(e)\}$, $H_N(e) = \bigcup_{r \ge 0} H^r_N(e)$ and $H_N = \bigcup_{e \in I} H_N(e)$.
- **The Rosati cover $R^m_N$.** The *$N$-th Rosati cover* $R^m_N$ (with parameter $m$) has universe $\bigcup H_N$; as a hypergraph its hyperedges are the members of $H_N$ together with the sub-hyperedges prescribed by $\tau_e$ for each $h \in H_N(e)$, and as a $\tau$-structure each tuple $\bar t \in \bigcup_{r \ge 0} K^r_N(e)$ carries the relational atoms specified by the atomic type $\tau_e$ of $e$. For the pair of covers associated with $N$, write $R_N = R^m_N$ and $R_{N^2} = R^m_{N^2}$ with $m = N^2$.

## Depends on

- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 3.1, equations (3.1)–(3.2) and Definition 3.3 (pp. 13–15).
