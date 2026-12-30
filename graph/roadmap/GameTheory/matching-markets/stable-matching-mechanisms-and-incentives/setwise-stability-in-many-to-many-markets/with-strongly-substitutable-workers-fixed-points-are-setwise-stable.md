# With strongly substitutable workers, fixed points are setwise stable

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) in which firms' preferences are substitutable and workers' preferences are [strongly substitutable](strongly-substitutable-preferences.md),

$$\mathcal E(P) = \mathrm{SW}(P) = \mathcal B(P) \qquad \text{and} \qquad \mathcal E(P) \subseteq \mathrm{IRC}(P),$$

with the [fix-point set](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md), the setwise stable matchings, the [bargaining set and the individually rational core](the-individually-rational-core-and-the-bargaining-set-of-many-to-many-matching.md).

## Depends on

- [Strongly substitutable preferences](strongly-substitutable-preferences.md)
- [The fixed-point set of the many-to-many operator](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [The individually rational core and the bargaining set of many-to-many matching](the-individually-rational-core-and-the-bargaining-set-of-many-to-many-matching.md)

## Proof depends on

- [Setwise stable and bargaining-set matchings are fixed points](setwise-stable-and-bargaining-set-matchings-are-fixed-points.md)
- [Fixed points of the many-to-many operator are individually rational matchings](../../many-to-many-stability/fixed-points-of-the-many-to-many-operator-are-individually-rational-matchings.md)

The inclusions $\mathrm{SW}(P), \mathcal B(P) \subseteq \mathcal E(P)$ hold in general. Let $\mu \in \mathcal E(P)$; it is an individually rational matching.

*The key step.* Let $\mu'$ be a matching in which some firm $f$ has $\mu'(f) \mathrel{P(f)} \mu(f)$, and in which every worker $w \in \mu'(f) \setminus \mu(f)$ has $\mu'(w)$ choice-closed with $\mu'(w) \mathrel{P(w)} \mu(w)$. This is impossible.

- $\mathrm{Ch}(\mu(f) \cup \mu'(f), P(f))$ is not inside $\mu(f)$, since otherwise it would equal $\mathrm{Ch}(\mu(f), P(f)) = \mu(f)$, while $\mu'(f)$ is a better subset. So pick $w$ in it with $w \in \mu'(f) \setminus \mu(f)$.
- Substitutability of $P(f)$ gives $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$, so $f \in V(w, \mu)$.
- Since $f \in \mu'(w) = \mathrm{Ch}(\mu'(w) \cup \{f\}, P(w))$ and $\mu'(w) \mathrel{P(w)} \mu(w)$, strong substitutability gives $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$.
- As $f \notin \mu(w)$, this choice is strictly better than $\mu(w)$. But $\mu(w) \cup \{f\} \subseteq V(w, \mu)$ and $\mu(w) = \mathrm{Ch}(V(w, \mu), P(w))$, a contradiction.

*Setwise stability.* Let $\langle W', F', \mu' \rangle$ be a setwise block. If $F' = \emptyset$, each $w \in W'$ has $\mu'(w) \subseteq \mu(w)$ and prefers it to $\mu(w)$, which contradicts individual rationality. So some $f \in F'$ has $\mu'(f) \mathrel{P(f)} \mu(f)$, and every $w \in \mu'(f) \setminus \mu(f)$ lies in $W'$, so it satisfies the key step's assumptions.

*Bargaining set.* Let $\langle W', F', \mu' \rangle$ be an objection.

- If some $s \in W' \cup F'$ has $\mu'(s) \ne \mathrm{Ch}(\mu'(s), P(s))$, then $\langle \emptyset, \{s\}, \mu'' \rangle$ or $\langle \{s\}, \emptyset, \mu'' \rangle$ is a counterobjection, where in $\mu''$ the agent $s$ keeps only $\mathrm{Ch}(\mu'(s), P(s))$.
- Otherwise the objection is a setwise block, which the previous step rules out.

*Individually rational core.* Let $\langle W', F', \mu' \rangle$ be an individually rational block.

- Some member is strictly better off. If it is a worker $w$, the same argument as above gives $f \in \mu'(w) \setminus \mu(w)$, and $f \in F'$ because blocks keep partners inside the coalition. Then $\mu'(f) \ne \mu(f)$ and $\mu'(f) \mathrel{R(f)} \mu(f)$, so $\mu'(f) \mathrel{P(f)} \mu(f)$.
- Every $w \in \mu'(f) \setminus \mu(f)$ is in $W'$, has $\mu'(w) \ne \mu(w)$ and $\mu'(w) \mathrel{R(w)} \mu(w)$, hence $\mu'(w) \mathrel{P(w)} \mu(w)$, and $\mu'(w)$ is choice-closed. The key step rules this out.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.2, the second statement of Theorem 6.4, and Section 12, Lemmas 12.3–12.5 with their proofs. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
