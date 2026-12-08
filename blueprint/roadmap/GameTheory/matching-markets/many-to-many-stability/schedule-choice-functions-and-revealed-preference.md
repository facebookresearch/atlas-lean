# Schedule choice functions and revealed preference

An agent chooses amounts of $n$ items, such as hours of work with each partner. Fix an upper bound $b \in \mathbb{R}^n_{\ge 0}$ and let $\bar B = \{x \in \mathbb{R}^n_{\ge 0} : x \le b\}$, ordered componentwise, with componentwise maximum $x \vee y$ and minimum $x \wedge y$. A *domain* is a set $B \subseteq \bar B$ closed under $\vee$ and $\wedge$; the main examples are $\bar B$ itself and its integer points. A *choice function* is a map $C : B \to B$ with $C(x) \le x$ for every $x \in B$. Its range $A = C(B)$ is the set of *acceptable schedules*.

- $C$ is *consistent* if $C(x) \le y \le x$ implies $C(y) = C(x)$.
- $C$ is *persistent* if $x \ge y$ implies $C(y) \ge C(x) \wedge y$.
- $C$ is *subadditive* if $C(x \vee y) \le C(x) \vee y$ for all $x, y \in B$.
- $C$ is *stationary* if $C(x \vee y) = C(C(x) \vee y)$ for all $x, y \in B$.

For acceptable schedules $x, y \in A$, $x$ is *revealed preferred* to $y$, written $x \succeq y$, if $C(x \vee y) = x$, and $x \succ y$ if moreover $x \ne y$.

With all bounds equal to $1$ on the integer points, a schedule is a set of partners, as in college admissions, and persistence is the substitutability of choices. When the entries share a unit, $|x| = \sum_i x(i)$ is the *size* of $x$.

## Expansion

Statement prerequisites:

None: the model uses only vectors bounded componentwise, their componentwise maximum and minimum, and the choice maps defined here.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 2, the choice functions and Section 2.1; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
