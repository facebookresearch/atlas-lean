# The reachability-graph constraint formula for counter simulation

Use the six transition labels $\Sigma=\{u_0,d_0,z_0,u_1,d_1,z_1\}$ of the two-counter simulation net. For a conjunctive $\nu$-calculus formula $\beta$ and a nonempty word $a_1\cdots a_m$ over $\Sigma$, define

$$
G(\beta)=\nu X.\left(\beta\wedge\bigwedge_{a\in\Sigma}[a]X\right),\qquad R(a_1\cdots a_m)=\nu X.\langle a_1\rangle\cdots\langle a_m\rangle X,
$$

with a fresh bound variable $X$ in each use. Consecutive modalities are nested with the leftmost one outermost. For letters $c,d,c',d'\in\Sigma$, set

$$
H(c,d,c',d')=G\bigl([c][d]\langle d'\rangle\langle c'\rangle\langle d\rangle\langle c\rangle\top\bigr).
$$

Let $\tau$ interchange $u_i$ and $d_i$ for each $i\in\{0,1\}$. Put

$$
S=\bigwedge_{(c,d)\in\{u_0,d_0\}\times\{u_1,d_1\}}\bigl(H(c,d,\tau(c),\tau(d))\wedge H(d,c,\tau(d),\tau(c))\bigr).
$$

The reachability-graph constraint formula is the closed formula

$$
\begin{aligned}
\Phi_{N_{\mathrm{sim}}}={}&\left(\bigwedge_{i=0}^{1}\bigl(R(u_i d_i)\wedge R(z_i)\bigr)\right)\wedge S\wedge\left(\bigwedge_{i=0}^{1}\mathsf{dis}_{d_i}\right)\\
&{}\wedge\left(\bigwedge_{i=0}^{1}G([u_i]\mathsf{en}_{d_i})\right)\wedge G([d_0][u_1]\mathsf{en}_{u_0})\\
&{}\wedge\bigwedge_{i=0}^{1}\left(\bigl(\nu X.([u_{1-i}]X\wedge\mathsf{en}_{z_i})\bigr)\wedge G([u_i]\mathsf{dis}_{z_i})\right).
\end{aligned}
$$

## Depends on

- [The two-counter simulation net](bounded-counter-simulation-net.md)
- [The conjunctive nu-calculus on prefix-closed languages](conjunctive-nu-calculus.md)

## Proof depends on

None.

## Sources

- Uli Schlachter, "Bounded Petri Net Synthesis from Modal Transition Systems is Undecidable", 27th International Conference on Concurrency Theory (CONCUR 2016), LIPIcs 59, Article 15 (2016), doi:10.4230/LIPIcs.CONCUR.2016.15; Sections 4.1–4.2 and the opening definition in Section 4.3, pp. 15:7–15:10.
