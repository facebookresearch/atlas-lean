# Multiversion serialization graph characterization of one-copy serializability

A multiversion database history is one-copy serializable if and only if there exists a version order on the written versions of every data item for which the resulting multiversion serialization graph is acyclic.

Let $H$ be a finite multiversion history over committed transactions $\mathcal{T}$ (augmented with initial transaction $T_0$ creating version $x_0$ for every item $x$, and with each transaction $T_i$ writing at most one version $x_i$ of any item $x$ and reading some previously written version $x_j$ on each read $r_i[x_j]$). Recall that $H$ is *one-copy serializable* (1SR) if it has the same reads-from relation as some serial single-version history over $\mathcal{T}$ (see [multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)). A *version order* $\ll$ for $H$ is a family of total orders $\ll_x$ on all versions of each item $x$ created by committed transactions in $H$ (with $x_0$ least).

Given a version order $\ll$, the *multiversion serialization graph* $\mathrm{MVSG}(H, \ll)$ is the directed graph on vertices $\mathcal{T}$ containing:

1. **Reads-from edges:** $T_i \to T_j$ whenever $T_j$ reads $x_i$ written by $T_i$ ($i \ne j$);
2. **Version-order edges:** for every read $r_k[x_j]$ and every write $w_i[x_i]$ with $i \notin \{j, k\}$:
   - if $x_i \ll_x x_j$, add $T_i \to T_j$;
   - if $x_j \ll_x x_i$, add $T_k \to T_i$.

**Theorem (Bernstein–Hadzilacos–Goodman, Section 5.2, Theorem 5.4).** A committed multiversion history $H$ is *one-copy serializable* (1SR) if and only if there exists a version order $\ll$ for $H$ such that $\mathrm{MVSG}(H, \ll)$ is acyclic.

## Proof sketch

- **Necessity.** Suppose $H$ is 1SR, hence reads-from equivalent to a serial single-version history $S_{\mathrm{ser}}$. Define $x_i \ll_x x_j$ iff $T_i$ precedes $T_j$ in $S_{\mathrm{ser}}$. Every reads-from edge $T_i \to T_j$ follows the serial order of $S_{\mathrm{ser}}$; for every read $r_k[x_j]$ and other write $w_i[x_i]$, if $x_i \ll_x x_j$ then $T_i$ precedes $T_j$ in $S_{\mathrm{ser}}$; if $x_j \ll_x x_i$ then $T_j$ precedes $T_i$ in $S_{\mathrm{ser}}$, and since $T_k$ reads $x_j$ (not $x_i$) in $S_{\mathrm{ser}}$, $T_k$ must precede $T_i$ in $S_{\mathrm{ser}}$. Thus every edge of $\mathrm{MVSG}(H, \ll)$ is consistent with the total order $S_{\mathrm{ser}}$, so $\mathrm{MVSG}(H, \ll)$ is acyclic.
- **Sufficiency.** Suppose $\mathrm{MVSG}(H, \ll)$ is acyclic and let $S_{\mathrm{ser}}$ be any topological sort of $\mathrm{MVSG}(H, \ll)$. For every read $r_k[x_j]$ in $H$, the reads-from edge puts $T_j$ before $T_k$ in $S_{\mathrm{ser}}$. No third writer $T_i$ of $x$ can lie strictly between $T_j$ and $T_k$ in $S_{\mathrm{ser}}$: if $x_i \ll_x x_j$ then $T_i \to T_j$ forces $T_i$ before $T_j$, and if $x_j \ll_x x_i$ then $T_k \to T_i$ forces $T_k$ before $T_i$. Hence $T_k$ reads $x_j$ in $S_{\mathrm{ser}}$ as well, so $H$ is 1SR.

## Depends on

- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)

## Proof depends on

- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987, ISBN 0-201-10715-5, [https://www.microsoft.com/en-us/research/publication/concurrency-control-and-recovery-in-database-systems/](https://www.microsoft.com/en-us/research/publication/concurrency-control-and-recovery-in-database-systems/), Section 5.2, Theorem 5.4.
- G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, Section 5.3, Theorem 5.4.
