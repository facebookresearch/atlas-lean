# Setwise stable and bargaining-set matchings are fixed points

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with arbitrary strict preferences,

$$\mathrm{SW}(P) \subseteq \mathcal E(P) \qquad \text{and} \qquad \mathcal B(P) \subseteq \mathcal E(P),$$

where $\mathcal E(P)$ is the [fix-point set](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md), $\mathrm{SW}(P)$ the setwise stable matchings and $\mathcal B(P)$ the [bargaining set](the-individually-rational-core-and-the-bargaining-set-of-many-to-many-matching.md).

## Depends on

- [The fixed-point set of the many-to-many operator](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [The individually rational core and the bargaining set of many-to-many matching](the-individually-rational-core-and-the-bargaining-set-of-many-to-many-matching.md)

## Proof depends on

None beyond the statement prerequisites.

Let $\mu$ be an individually rational matching not in $\mathcal E(P)$. As in the definition of $T$, individual rationality gives $\mu(f) \subseteq U(f, \mu)$ and $\mu(w) \subseteq V(w, \mu)$. Suppose $C = \mathrm{Ch}(U(f, \mu), P(f)) \ne \mu(f)$ for some firm $f$; the case of a worker is the same with the roles exchanged, and no assumption on preferences is used.

*The objection.* Let $F' = \{f\}$ and $W' = C \setminus \mu(f)$. Define $\mu'$ by $\mu'(f) = C$, by $\mu'(w) = \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for $w \in W'$, by $\mu'(w) = \mu(w) \setminus \{f\}$ for $w \in \mu(f) \setminus C$, and by $\mu'(w) = \mu(w)$ for the other workers. Each other firm's set is read off from the workers'.

- $\mu'$ is a matching. For $w \in W'$, $w \in U(f, \mu)$, so $f \in \mu'(w)$, and a firm $g \ne f$ dropped by $w$ loses $w$.
- $\mu'(f) \setminus \mu(f) = W'$, and $\mu'(w) \setminus \mu(w) \subseteq \{f\}$ for $w \in W'$.
- $C$ is the best subset of $U(f, \mu) \supseteq \mu(f)$ and differs from $\mu(f)$, so $\mu'(f) \mathrel{P(f)} \mu(f)$. Each $w \in W'$ has $f \in \mu'(w)$ and $f \notin \mu(w)$, and $\mu'(w)$ is the best subset of $\mu(w) \cup \{f\}$, so $\mu'(w) \mathrel{P(w)} \mu(w)$.
- All the sets $\mu'(s)$ for $s \in W' \cup F'$ are choices, hence choice-closed.

So $\langle W', F', \mu' \rangle$ is a setwise block, and $\mu \notin \mathrm{SW}(P)$.

*No counterobjection.* It is also an objection. Let $\langle W'', F'', \mu'' \rangle$ be an objection to $\mu'$ with $W'' \subseteq W'$ and $F'' \subseteq F'$.

- If $f \in F''$, then $\mu''(f) \setminus \mu'(f) \subseteq W'' \subseteq \mu'(f)$, so $\mu''(f) \subseteq \mu'(f)$. As $\mu'(f)$ is choice-closed, $f$ does not prefer $\mu''(f)$ to it.
- If $F'' = \emptyset$, every $w \in W''$ has $\mu''(w) \subseteq \mu'(w)$, and $\mu'(w)$ is choice-closed.
- Either way the counterobjection fails the strict improvement. So the objection has no counterobjection, and $\mu \notin \mathcal B(P)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.2, the first statement of Theorem 6.4, and Section 12, Lemmas 12.1 and 12.2 with their proofs. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
