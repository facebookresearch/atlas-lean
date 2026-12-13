# Exactly `g` of finitely many events

For a finite measure `μ`, measurable events
$A_i$ indexed by a finite type and $g \in \mathbb{N}$, inclusion–exclusion gives

$$\mu\{\omega : \#\{i : \omega \in A_i\} = g\} =
  \sum_{J,\ |J| \ge g} (-1)^{|J| - g} \binom{|J|}{g} \mu\Big(\bigcap_{i \in J} A_i\Big),$$

the sum running over the subsets `J` of the index type with at least `g` elements.

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter IV, Section 3 (the realization of `m` among `N` events), equation (3.1), stated there for discrete probability spaces.
