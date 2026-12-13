# Smoothness and sign restrictions are polyhedra, and relative-magnitude restrictions are finite unions of polyhedra

Use the index conventions of the [standard restriction classes](trend-restriction-classes.md): $\delta_0 = 0$, an index ranges only over periods for which every coordinate named exists, and $s < 0$ means $s \in \{-\underline T, \dots, -1\}$.

**Theorem.** Let $M \ge 0$ and $\bar M \ge 0$.

1. The classes $\Delta^{\mathrm{SD}}(M)$, $\Delta^{\mathrm{PB}}$ and $\Delta^{\mathrm{I}}$, and their intersections $\Delta^{\mathrm{SDPB}}(M)$ and $\Delta^{\mathrm{SDI}}(M)$, are [polyhedral](polyhedral-trend-restrictions.md).
2. For $s \in \{-\underline T, \dots, -1\}$ let

    $$
    \Delta^{\mathrm{RM}}_{s,+}(\bar M) = \{\delta : |\delta_{t+1} - \delta_t| \le \bar M(\delta_{s+1} - \delta_s) \text{ for all } t \ge 0\}, \qquad \Delta^{\mathrm{RM}}_{s,-}(\bar M) = \{\delta : |\delta_{t+1} - \delta_t| \le -\bar M(\delta_{s+1} - \delta_s) \text{ for all } t \ge 0\}.
    $$

    Each of these sets is polyhedral, and

    $$
    \Delta^{\mathrm{RM}}(\bar M) = \bigcup_{s=-\underline T}^{-1} \bigl(\Delta^{\mathrm{RM}}_{s,+}(\bar M) \cup \Delta^{\mathrm{RM}}_{s,-}(\bar M)\bigr).
    $$

3. Let $\underline T \ge 2$ and write $D_t(\delta) = (\delta_{t+1} - \delta_t) - (\delta_t - \delta_{t-1})$. For $s \in \{-\underline T + 1, \dots, -1\}$ let

    $$
    \Delta^{\mathrm{SDRM}}_{s,\pm}(\bar M) = \{\delta : |D_t(\delta)| \le \pm \bar M D_s(\delta) \text{ for all } t \ge 0\}.
    $$

    Each of these sets is polyhedral, and $\Delta^{\mathrm{SDRM}}(\bar M)$ is the union of the $2(\underline T - 1)$ sets $\Delta^{\mathrm{SDRM}}_{s,+}(\bar M)$ and $\Delta^{\mathrm{SDRM}}_{s,-}(\bar M)$.

**Proof.** For linear functions $x$ and $y$ of $\delta$ and a constant $c$, the condition $|x(\delta)| \le y(\delta) + c$ is equivalent to the two linear inequalities $x(\delta) - y(\delta) \le c$ and $-x(\delta) - y(\delta) \le c$; a condition $\delta_t \ge 0$ or $\delta_t \ge \delta_{t-1}$ is one linear inequality; and a finite conjunction of linear inequalities is a polyhedron, obtained by stacking the rows. Each class in part 1, and each set $\Delta^{\mathrm{RM}}_{s,\pm}(\bar M)$ and $\Delta^{\mathrm{SDRM}}_{s,\pm}(\bar M)$, is a finite conjunction of such conditions, since the second differences $D_t(\delta)$ and the first differences $\delta_{t+1} - \delta_t$ are linear in $\delta$; intersections of polyhedra are polyhedra.

For the union in part 2, let $m(\delta) = \max_{s<0} |\delta_{s+1} - \delta_s|$. If $\delta \in \Delta^{\mathrm{RM}}_{s,\pm}(\bar M)$, then

$$
\pm \bar M(\delta_{s+1} - \delta_s) \le \bar M |\delta_{s+1} - \delta_s| \le \bar M m(\delta)
$$

because $\bar M \ge 0$, so $\delta \in \Delta^{\mathrm{RM}}(\bar M)$. Conversely, if $\delta \in \Delta^{\mathrm{RM}}(\bar M)$, choose $s^*$ with $|\delta_{s^*+1} - \delta_{s^*}| = m(\delta)$; then $\bar M m(\delta) = \bar M(\delta_{s^*+1} - \delta_{s^*})$ if $\delta_{s^*+1} \ge \delta_{s^*}$ and $\bar M m(\delta) = -\bar M(\delta_{s^*+1} - \delta_{s^*})$ otherwise, so $\delta \in \Delta^{\mathrm{RM}}_{s^*,+}(\bar M)$ or $\delta \in \Delta^{\mathrm{RM}}_{s^*,-}(\bar M)$. Part 3 is the same argument with $D_s(\delta)$ in place of $\delta_{s+1} - \delta_s$, the maximum in $\Delta^{\mathrm{SDRM}}(\bar M)$ ranging over $s \in \{-\underline T + 1, \dots, -1\}$.

## Depends on

- [Polyhedral trend restrictions](polyhedral-trend-restrictions.md)
- [Relative-magnitude, smoothness and sign restrictions on differential trends](trend-restriction-classes.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete and uses only the definitions.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 2.4.7, the paragraph after Definition 1, with footnote 11 ($\Delta^{\mathrm{SD}}(M)$ as a polyhedron) and footnote 12 (the polyhedra $\Delta^{\mathrm{RM}}_{s,\pm}(\bar M)$ and the union). The source states the $\Delta^{\mathrm{SDRM}}$ case without writing out the polyhedra; part 3 writes them out in the same way.
