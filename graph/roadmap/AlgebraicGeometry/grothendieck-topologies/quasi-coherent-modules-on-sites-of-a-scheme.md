# Quasi-coherent modules on the big and small sites of a scheme

Let $S$ be a scheme and $\tau$ one of the Zariski, étale, smooth, syntomic and fppf topologies. For a
quasi-coherent $\mathcal{O}_S$-module $\mathcal{F}$, let $\mathcal{F}^a$ be the $\mathcal{O}$-module on the big
site $(\mathit{Sch}/S)_\tau$ given by $(f \colon T \to S) \mapsto \Gamma(T, f^*\mathcal{F})$, and, when $\tau$
is the Zariski or the étale topology, the $\mathcal{O}$-module given by the same rule on the small site
$S_\tau$. Then:

1. $\mathcal{F} \mapsto \mathcal{F}^a$ is an equivalence from the category of quasi-coherent
   $\mathcal{O}_S$-modules to the category of quasi-coherent $\mathcal{O}$-modules on $(\mathit{Sch}/S)_\tau$;
2. for $\tau$ the Zariski or the étale topology, $\mathcal{F} \mapsto \mathcal{F}^a$ is an equivalence from
   the category of quasi-coherent $\mathcal{O}_S$-modules to the category of quasi-coherent
   $\mathcal{O}$-modules on the small site $S_\tau$.

Here an $\mathcal{O}$-module on a ringed site is quasi-coherent when, locally on the site, it has a global
presentation by direct sums of copies of $\mathcal{O}$ (Stacks Project, Modules on Sites, Definition 18.23.1,
Tag 03DL).

## Proof depends on

- [Fpqc descent for quasi-coherent sheaves](../algebraic-stacks/flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md),
  for the effectivity of descent data for quasi-coherent sheaves along a $\tau$-covering of $S$

## Sources

- The Stacks Project, Descent, Section 35.8 (Tag 03DR), <https://stacks.math.columbia.edu/tag/03DR>:
  Definition 35.8.2 (Tag 03DU), the module $\mathcal{F}^a$ on the big and small sites; Lemma 35.8.7 (Tag
  03DV), $\mathcal{F}^a$ is quasi-coherent; Lemma 35.8.8 (Tag 0GN7), full faithfulness; Proposition 35.8.9
  (Tag 03DX), <https://stacks.math.columbia.edu/tag/03DX>, and its proof, which produces a descent datum
  relative to a $\tau$-covering and applies Proposition 35.5.2 (Tag 023T). See also Étale Cohomology,
  Theorem 59.17.4 (Tag 03OJ), <https://stacks.math.columbia.edu/tag/03OJ>.
