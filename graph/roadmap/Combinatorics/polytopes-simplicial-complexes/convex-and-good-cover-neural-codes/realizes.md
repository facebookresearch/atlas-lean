# Realization of a neural code

For a stimulus space `X ⊆ ℝ^d` and sets `U i ⊆ X`, the family
`U` realizes `C` if for every `σ ⊆ Fin n`, `σ ∈ C` exactly when the region
$(\bigcap_{i\in\sigma} U_i)\setminus (\bigcup_{j\notin\sigma} U_j)$ is nonempty.
The empty intersection is all of `X`, and the empty union is empty. Thus the empty word belongs
exactly when some stimulus lies in none of the `U i`. An empty stimulus space realizes only the
empty code. Neither openness nor convexity is required. See Chen, Frick and Shiu,
Definition 2.1(2) and equation (2.1), p. 46.
