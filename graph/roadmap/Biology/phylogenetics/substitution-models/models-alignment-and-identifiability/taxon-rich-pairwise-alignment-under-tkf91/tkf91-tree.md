# Two-state TKF91 on a tree

Positive rates and a binary probability law define the
nonexplosive continuous-time chain of independent local substitutions, deletions and births,
including births from the immortal link. Its sequence generator aggregates events sharing a
destination. Its exit rate from `σ`, excluding same-digit resampling, is
`λ(|σ|+1) + μ|σ| + η π(1) |σ|₀ + η π(0) |σ|₁`, where `|σ|₀` and `|σ|₁` count the digits `0`
(`false`) and `1` (`true`) (Legried–Roch, eq. (2) and appendix Lemma 6). When `λ < μ`, its
stationary length
is geometric, conditional letters are independent with law `π`, and the length tail above `L`
is `(λ / μ)^(L+1)`. The stationary sequence law is invariant under `transition` at every
nonnegative time. Starting a finite rooted binary ultrametric tree at stationarity and using
independent edge inputs gives this stationary law at every point. Site identities follow
Legried–Roch's Section 2.2 convention: repeated insertions place the fresh identity at the
beginning of the equal-digit run, and deletions remove its first identity, regardless of the
selected gap or site. Substitution preserves identity; `Homologous` and `TrueAlignment` use
these convention-based identities rather than unobservable literal genealogy within repeated
runs. Almost surely, at every valid point the site identifiers are distinct; two sites are
`Homologous` exactly when they share an identifier (`SameSite`); and an alignment of
observations at valid points is a `TrueAlignment` exactly when its columns hold the
homologous pairs (Section 2.2).

The rooted binary tree condition follows the source's Section 2.1; finiteness is represented
by `RTree`. Edge lengths are time units, including zero, without substitution-rate rescaling.
The empty word is included, as required by the geometric law at length zero.

## Sources

- B. Legried and S. Roch, "Pairwise sequence alignment at arbitrarily large evolutionary distance", Annals of Applied Probability 34 (2024), 2714–2732, https://doi.org/10.1214/23-aap2009; arXiv:2207.12543, Section 2.1, Definition 1 and equation (1), Section 2.2 (homology and true alignment), and appendix Lemma 6 (total rate). J. L. Thorne, H. Kishino and J. Felsenstein, "An evolutionary model for maximum likelihood alignment of DNA sequences", Journal of Molecular Evolution 33 (1991), 114–124, https://doi.org/10.1007/BF02193625.
