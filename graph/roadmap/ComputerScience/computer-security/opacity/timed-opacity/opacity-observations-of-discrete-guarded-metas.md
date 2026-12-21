# Time and energy observations for opacity

Consider only runs of a discrete guarded multi-energy timed automaton that end at a final location. Such a run is **private** if any location along it, including the initial one, is private. Otherwise it is **public**.

For a run of duration $d$ with final energy vector $v$, the observation is $d$ for execution time (ET), $v$ for energy (EN) and the pair $(d,v)$ for ET-EN. In the last case both coordinates must come from the same run.

For a fixed observation rule $O$, let $S_O$ and $T_O$ be the sets of observations of private and public runs, respectively. The three opacity conditions for $O$ are:

- **Existential:** $S_O\cap T_O\ne\varnothing$.
- **Weak:** $S_O\subseteq T_O$.
- **Full:** $S_O=T_O$.

The tests also apply when one or both sets are empty. For each condition $\delta$ and $O\in\{\mathrm{EN},\mathrm{ET\text{-}EN}\}$, write $Q_{\delta,O}(n)$ for the predicate that $n$ codes a discrete guarded META with one clock and two energies satisfying that condition for $O$. All other codes are rejected.

## Depends on

- [Discrete guarded multi-energy timed automata](discrete-guarded-metas.md)
- [Runs and location reachability in discrete guarded METAs](runs-of-discrete-guarded-metas.md)

## Proof depends on

None.

## Sources

- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [extended author version of the SAC 2026 paper](https://arxiv.org/pdf/2512.04950v1) (arXiv:2512.04950v1, 2025), §3, Definitions 3 and 4, pp. 4–5 (run classes, ET and EN); §3, p. 5 and §C.1, Definition 10, p. 15 (ET-EN); §3.1 and §5, Proposition 2, pp. 5–6 (decision problems and dimensions).
