# $\bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)} \subseteq T_{a,b}$

Let
$a, b \in \mathbb{Q}^\times$ and let $t \in \mathbb{Q}$ satisfy $|t|_p \le 1$ for every prime
$p \in \Delta_{a,b}$, and $t \in [-4, 4]$ when $a < 0$ and $b < 0$. Then
$t \in S_{a,b} + S_{a,b}$.

The proof: $t = \pm 4$ is $\pm 2 \pm 2$. Otherwise choose, for every prime $p \in \Delta_{a,b}$,
the centre $s_p$ of `Rat.exists_forall_norm_sub_lt_mem_reducedTraceSet`, and $s_\infty = t/2$;
approximate them by one $s \in \mathbb{Q}$ (weak approximation). Then $s$ and $t - s$ lie in
$S_{a,b}(\mathbb{Q}_p)$ for every prime $p \in \Delta_{a,b}$ and, when $a, b < 0$, in
$[-2, 2]$; by Fact (e) (`Rat.mem_reducedTraceSet_iff`) they lie in $S_{a,b}$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 7: "Now pick $t \in \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$. For each $p \in \Delta_{a,b}$, there is some $s_p \in \mathbb{Z}_p$ such that $s_p, t - s_p \in V_p$. If $t = \pm 4$ then, clearly, $t = \pm 2 \pm 2 \in S_{a,b} + S_{a,b} = T_{a,b}$. If $t \neq \pm 4$ and $\infty \in \Delta_{a,b}$ we can choose $s_\infty \in \mathbb{Z}_\infty = [-4, 4] \subseteq \mathbb{R}$ such that $s_\infty, t - s_\infty \in \,]-2, 2[$. Now approximate the finitely many $s_p \in \mathbb{Z}_p$ ($p \in \Delta_{a,b}$) by a single $s \in \mathbb{Q}$", and "This guarantees that for all $p \in \Delta_{a,b}$ $s, t - s \in V_p \subseteq S_{a,b}(\mathbb{Q}_p)$, and hence, by Fact (e), that $s, t - s \in S_{a,b} = S_{a,b}(\mathbb{Q})$."
