# A reset leaves the old counter tokens behind

Let $p,u,d,s$ be pairwise distinct π-calculus channels for the pointer, increment, decrement, and reset, respectively. Put $V_a=\overline p\langle a\rangle.0$ and $U_a=\nu b.(\overline a\langle b\rangle.0)$, with $b$ fresh. Write $U_a^{\mid r}$ for $r$ parallel copies of $U_a$, with distinct bound dummy names and with $U_a^{\mid 0}=0$. Use the replicated counter server

$$
C= !\bigl(p(v).\bigl(u(x_u).(U_v\mid V_v)+d(x_d).v(y).V_v+s(x_s).\nu w.V_w\bigr)\bigr).
$$

Let $K$ and $E$ be ordinary π-terms, let $r\in\mathbb N$ (including zero), and let $t$ be distinct from $p,u,d,s$ and not free in either $K$ or $E$. A reset request with continuation $K$ is $S=\nu c.(\overline s\langle c\rangle.K)$, where $c$ is a fresh dummy name. Choose all auxiliary bound names distinct and fresh for the surrounding terms, renaming bound names as needed. Here $\to$ denotes one reduction and $\equiv$ denotes structural congruence.

From $(\nu t.(V_t\mid U_t^{\mid r}))\mid C\mid S\mid E$, taking first the communication between the pointer and the server on $p$, then the communication between that server copy and $S$ on $s$, gives in two reductions a term structurally congruent to

$$
G_r\mid(\nu t'.V_{t'})\mid C\mid K\mid E,\qquad G_r=\nu t.U_t^{\mid r},
$$

where $t'$ is fresh. For $r=0$, $G_r\equiv 0$. For $r>0$, $G_r\not\equiv 0$ and there is no $Q$ with $G_r\to Q$. Moreover, if $t$ is not free in $H$ and $G_r\mid H\to Q$, then there is a term $H'$ with $H\to H'$ and $Q\equiv G_r\mid H'$. Thus reductions in the surrounding term leave the positive residue intact up to structural congruence.

## Depends on

- [Plain π-terms](../hierarchical-pi-calculus-terms/term.md)
- [Prefixes](../hierarchical-pi-calculus-terms/prefix.md)
- [Guarded choices](../hierarchical-pi-calculus-terms/choice.md)
- [Structural congruence](../hierarchical-pi-calculus-terms/cong.md)
- [Reduction](../hierarchical-pi-calculus-terms/reduces.md)

## Proof depends on

None.

## Sources

- Emanuele D’Osualdo and C.-H. Luke Ong, "On Hierarchical Communication Topologies in the π-calculus", ESOP (2016), doi:10.1007/978-3-662-49498-1_7; arXiv:1601.01725v2, Appendix F.1, p. 41 (counter server), and Appendix F.2, pp. 41–42 (zero and positive reset cases).
