# Q-factor of a split with no bidirected edge across it

Let $b$ be a Bayesian network on $n$
nodes with values in a finite nonempty set and $L$ a set of latent nodes, and for a set $S$ of
observed nodes let $Q[S](v)$ be the Q-factor of $S$ at the observed values $v$. If $T \subseteq H$
are sets of observed nodes and no bidirected edge of the latent projection joins a node of $T$ to a
node of $H \setminus T$, then $Q[H](v) = Q[T](v)\, Q[H \setminus T](v)$. The split follows from the
decomposition of a Q-factor over the c-components of a set, `qFactor_eq_prod_cComponentsIn`.

## Sources

- J. Tian and J. Pearl, "On the identification of causal effects", technical report R-290-L, http://ftp.cs.ucla.edu/pub/stat_ser/R290-L.pdf, Lemma 4(i), Eq. (70). The technical report is unrefereed.
