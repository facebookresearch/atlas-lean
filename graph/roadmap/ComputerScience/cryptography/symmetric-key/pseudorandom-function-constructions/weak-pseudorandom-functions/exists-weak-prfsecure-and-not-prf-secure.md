# If PRFs exist, some weak PRF is not a PRF

Let $m : \mathbb{N} \to \mathbb{N}$ with
$m(n) > 0$ for infinitely many $n$, and for every $n$ let $K_n$ and $S_n$ be finite nonempty sets.
Write $\{0,1\}^\ell$ for the set of maps $\{0, \dots, \ell - 1\} \to \{0, 1\}$ and $0^\ell$ for
the all-zero one. Fix a class of admissible adversary families for the weak PRF experiment of
keyed functions $K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$, with coins in $S_n$, and, for every
$q : \mathbb{N} \to \mathbb{N}$, a class of admissible PRF distinguisher families with coins in
$S_n \times (\{0,1\}^n)^{q(n)}$. Assume that for every admissible adversary family $D$ there is
$q$, bounded by a polynomial, such that each $D_n$ makes at most $q(n)$ oracle calls along every
path, whatever the answers, and the family of distinguishers built from the $D_n$ with tapes of
$q(n)$ inputs is admissible for $q$; and that for some $q$ the distinguisher
family that queries $0^n$ and outputs $1$ exactly when the answer is $0^{m(n)}$ is admissible for
$q$. If some family $F_n : K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$ is PRF-secure relative to the
admissible distinguisher families for every $q$, then some family
$G_n : K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$ is a weak PRF relative to the
admissible adversary families and, for some $q$, is not PRF-secure relative to the admissible
distinguisher families for $q$.

Efficiency is not modelled: the restriction to efficient adversaries and distinguishers is
whatever the two classes encode, and the assumptions on the classes are added here, as is the
hypothesis that $m(n) > 0$ for infinitely many $n$.

## Sources

- derived here, for the claim of D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, which announces weakly secure PRFs that are not secure, and Exercise 4.2, which asks for one, with outputs in $\{0,1\}^n$ and a super-polynomial set of inputs.
