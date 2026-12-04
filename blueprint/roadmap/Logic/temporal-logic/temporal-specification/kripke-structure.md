# Kripke structure with initial states

For a state type $S$ and an atomic proposition type
$AP$, this bundles a relation $T \subseteq S \times S$ (the transitions with the sole label `()`),
a set $I \subseteq S$ of initial states, and a valuation $L : S \to \mathcal{P}(AP)$.
Neither $S$ nor $I$ is required to be nonempty, and neither finiteness nor totality is imposed.
This is the tuple of Biere, Cimatti, Clarke, and Zhu, §3, Definition 1, without the finiteness
restriction.
