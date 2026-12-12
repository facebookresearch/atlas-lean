# Root ancestral configurations as a type

Let $t$ be the common labeled topology of a
species tree $S$ and a gene tree $G$. This is the set of root configurations (`rootConfigs`) as a
type, ordered by coalescence: $a \le b$ when $b$ is obtained from $a$ by coalescing some (possibly
no) lineages, that is, by a finite sequence of `CoalescenceStep`s
(`RootConfig.le_iff_reflTransGen`). When the root of $t$ is internal, it is the set $C(S)$ of root
ancestral configurations; for a single leaf it has one element, the empty configuration.
