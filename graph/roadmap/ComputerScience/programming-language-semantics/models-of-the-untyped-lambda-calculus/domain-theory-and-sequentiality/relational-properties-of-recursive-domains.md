# Pitts: relational properties of domains via the minimal invariant

If a recursive domain is a minimal invariant, every admissible action of its defining functor on relations has exactly one invariant relation, and a mixed induction–coinduction principle compares any two admissible relations satisfying matching closure conditions.

**Theorem (Pitts, 1996).** Let $F$ be a locally continuous functor of mixed variance on pointed $\omega$-cpos and strict continuous maps, contravariant in its first and covariant in its second argument, and let $i : F(D, D) \to D$ be an isomorphism. Say that $D$ is a *minimal invariant* when the identity of $D$ is the least fixed point of the continuous map $\delta(e) = i \circ F(e, e) \circ i^{-1}$ on strict continuous endomaps of $D$. An *admissible relation* on a pointed $\omega$-cpo is a binary relation containing the pair $(\bot, \bot)$ and closed under least upper bounds of $\omega$-chains of related pairs. For a strict continuous map $f$ write $f : R \subset S$ when $(x, y) \in R$ implies $(f x, f y) \in S$. An *admissible action* of $F$ on $D$ assigns to admissible relations $R, S$ on $D$ an admissible relation $\Phi(R, S)$ on $F(D, D)$ such that for all strict continuous endomaps $f, g$ of $D$,

$$
f : R' \subset R \;\text{ and }\; g : S \subset S' \quad\Longrightarrow\quad F(f, g) : \Phi(R, S) \subset \Phi(R', S').
$$

Write $i \Phi(R, S) = \{(i u, i v) : (u, v) \in \Phi(R, S)\}$. If $D$ is a minimal invariant, then for every admissible action $\Phi$:

1. (Mixed induction and coinduction.) For all admissible relations $R, S$ on $D$, if $i \Phi(S, R) \subseteq R$ and $S \subseteq i \Phi(R, S)$, then $S \subseteq R$.
2. (Invariant relations.) There is exactly one admissible relation $\Delta$ on $D$ with $\Delta = i \Phi(\Delta, \Delta)$.
3. In particular, if $\Phi(=_D, =_D)$ is the equality relation on $F(D, D)$, then $\Delta$ is the equality relation on $D$.

## Expansion

Part 1: let $e_0 = \bot$ and $e_{n+1} = \delta(e_n)$. By induction $e_n : S \subset R$ for all $n$: the base case holds because $R$ contains $(\bot, \bot)$; for the step, a pair in $S$ is sent by $i^{-1}$ into $\Phi(R, S)$, then by $F(e_n, e_n)$ into $\Phi(S, R)$ using the action condition with $f = g = e_n$, and then by $i$ into $R$. The maps $e_n$ form an $\omega$-chain whose least upper bound is the identity by minimal invariance, and admissibility of $R$ gives $\mathrm{id} : S \subset R$, that is $S \subseteq R$.

Part 2: taking $f = g = \mathrm{id}$ shows that $\Phi$ is antitone in its first and monotone in its second argument. Admissible relations on $D$ form a complete lattice under inclusion, so the monotone map $(R^-, R^+) \mapsto (i \Phi(R^+, R^-), i \Phi(R^-, R^+))$ on pairs ordered by reverse inclusion in the first and inclusion in the second component has a fixed point $(R^-, R^+)$ by the Knaster–Tarski theorem. Applying part 1 twice, once with $(S, R) = (R^-, R^+)$ and once with $(S, R) = (R^+, R^-)$, gives $R^- = R^+$, an invariant relation. For uniqueness, if $\Delta_1$ and $\Delta_2$ are invariant, a simultaneous induction shows $e_n : \Delta_1 \subset \Delta_2$ and $e_n : \Delta_2 \subset \Delta_1$ for all $n$, and minimal invariance gives $\Delta_1 = \Delta_2$. Part 3 holds because equality is then invariant, $i$ being a bijection.

These principles are the tool Pitts uses to construct logical relations for languages with recursive types, by taking the action $\Phi$ from the type structure; each such application to a specific language is a separate theorem with its own operational hypotheses.

Key unstated prerequisites needed before this node is ready for formalization:

- Pointed $\omega$-cpos, strict continuous maps and locally continuous mixed-variance functors.
- Minimal invariants, and Kleene's theorem presenting the least fixed point of $\delta$ as the least upper bound of its iterates from $\bot$.
- Admissible relations, their closure under arbitrary intersections, and admissible actions of a functor.
- The Knaster–Tarski fixed-point theorem on the lattice of pairs of admissible relations.

## Depends on

- [Kleene's fixed-point theorem for pointed dcpos](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/map-i-sup-iterate-bot.md)

## Proof depends on

- [Kleene's fixed-point theorem for pointed dcpos](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/map-i-sup-iterate-bot.md)
- [Conjugation of ω-Scott-continuous maps](../../../../Order/fixed-points-domain-theory/embedding-projection-pairs/arrow-map.md)

## Sources

- A. M. Pitts, "Relational properties of domains", *Information and Computation* 127(2) (1996), 66–90, [https://doi.org/10.1006/inco.1996.0052](https://doi.org/10.1006/inco.1996.0052) (minimal invariants, admissible actions of functors on relations, existence and uniqueness of invariant relations and the associated mixed induction–coinduction principle).
