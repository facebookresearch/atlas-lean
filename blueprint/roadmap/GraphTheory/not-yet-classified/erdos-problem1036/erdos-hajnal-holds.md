# Erdos Hajnal holds

Resolved true: Shelah proved the Erdos-Renyi question: an n-vertex graph with no clique or
independent set larger than c log n has 2^{Omega_c(n)} pairwise non-isomorphic induced
subgraphs. mainClaim matches, with natural log since the constant absorbs the base. alonHajnal
is the weaker exp(n (log n)^{-O(log log n)}) bound and is also implied by mainClaim. erdosHajnal
assumes no balanced biclique K_{k,k} with 2k > c log n in G or its complement. A clique on 2k
vertices contains K_{k,k}, so that hypothesis bounds clique and independence numbers by c log n
+ 2, and mainClaim (with a larger c) implies erdosHajnal as well. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target
holds: Erdos-Hajnal [ErHa89b]; also a corollary of mainClaim via the clique-contains-biclique
argument. Source: Erdos Problems #1036, https://www.erdosproblems.com/1036; formal-conjectures
ErdosProblems/1036.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem1036`.
