# Every PRF is a weak PRF

For every $n$ let $K_n$, $X_n$, $Y_n$ and $S_n$ be finite
nonempty sets and let $F_n : K_n \to X_n \to Y_n$ be a keyed function. Fix a class of admissible
adversary families for the weak PRF experiment, with coins in $S_n$, and, for every
$q : \mathbb{N} \to \mathbb{N}$, a class of admissible PRF distinguisher families with coins in
$S_n \times X_n^{q(n)}$. Assume that for every admissible adversary family $D$ there is $q$ such
that each $D_n$ makes at most $q(n)$ oracle calls along every path, whatever the answers, and the
family of distinguishers built from the $D_n$ with tapes of $q(n)$ inputs is admissible for $q$.
If $F$ is PRF-secure relative to the admissible distinguisher families for every $q$, then $F$ is a
weak PRF relative to the admissible adversary families.

Efficiency is not modelled: the restriction to efficient adversaries and distinguishers is
whatever the two classes encode, and the assumption relating the classes is added here.

## Sources

- derived here, from the equality of the weak PRF advantage with the PRF advantage of the distinguisher built from the adversary, for the claim of D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, which calls weak security (Definition 4.3) a weaker property than PRF security (Definition 4.2).
