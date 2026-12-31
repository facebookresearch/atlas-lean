# The offer map embeds many-to-many fixed points in set inclusion

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with [strongly substitutable](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences.md) preferences, order [pre-matchings](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/pre-matching.md) by inclusion, $\nu' \sqsubseteq \nu$ if $\nu'(f) \subseteq \nu(f)$ and $\nu(w) \subseteq \nu'(w)$ for all $f, w$. This is a lattice with $(\nu \sqcup \nu')(f) = \nu(f) \cup \nu'(f)$ and $(\nu \sqcup \nu')(w) = \nu(w) \cap \nu'(w)$, and the dual meet. The pre-matchings under [the preference order](the-preference-order-on-many-to-many-pre-matchings.md) $\le$ also form a lattice: the join $\nu \vee \nu'$ gives each firm $f$ the $R(f)$-better of $\nu(f), \nu'(f)$ and each worker $w$ the $R(w)$-worse of $\nu(w), \nu'(w)$, and the meet $\nu \wedge \nu'$ gives each firm the $R(f)$-worse and each worker the $R(w)$-better. Let $\psi\nu$ be the pre-matching with $(\psi\nu)(f) = U(f, \nu)$ and $(\psi\nu)(w) = V(w, \nu)$.

1. $\psi$ is a lattice homomorphism from pre-matchings under $\le$ into pre-matchings under $\sqsubseteq$.
2. If $\mu \vee \mu'$ and $\mu \wedge \mu'$ are matchings for all $\mu, \mu' \in \mathcal E(P)$, then $\mathcal E(P)$ is a distributive sublattice of the pre-matchings under $\le$, and $\psi$ restricted to $\mathcal E(P)$ is a lattice isomorphism onto its image under $\sqsubseteq$.

## Depends on

- [The preference order on many-to-many pre-matchings](the-preference-order-on-many-to-many-pre-matchings.md)
- [Workers willing to add a firm](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/willing-workers.md)
- [Firms willing to hire a worker](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/willing-firms.md)
- [The fixed-point set of the many-to-many operator](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [Strongly substitutable preferences](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences.md)

## Proof depends on

- [Fixed points of the many-to-many operator are individually rational matchings](../../many-to-many-stability/fixed-points-of-the-many-to-many-operator-are-individually-rational-matchings.md)
- [Strongly substitutable preferences are substitutable](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences-are-substitutable.md)

*Offers of joins and meets.* For all $\nu, \nu'$:

$$U(f, \nu \vee \nu') = U(f, \nu) \cup U(f, \nu'), \qquad V(w, \nu \vee \nu') = V(w, \nu) \cap V(w, \nu'),$$

and dually for $\nu \wedge \nu'$.

- Let $w \in U(f, \nu \vee \nu')$. The set $(\nu \vee \nu')(w)$ is $\nu(w)$ or $\nu'(w)$, so $w \in U(f, \nu)$ or $w \in U(f, \nu')$.
- Conversely, let $w \in U(f, \nu)$. As $\nu(w)$ is weakly preferred to $(\nu \vee \nu')(w)$, strong substitutability gives $w \in U(f, \nu \vee \nu')$.
- For $V$: let $f \in V(w, \nu \vee \nu')$, and say $(\nu \vee \nu')(f) = \nu(f)$, which is weakly preferred to $\nu'(f)$. Then $f \in V(w, \nu)$, and strong substitutability gives $f \in V(w, \nu')$. Conversely, $f$ in both sets is in $V(w, \nu \vee \nu')$ because $(\nu \vee \nu')(f)$ is $\nu(f)$ or $\nu'(f)$.
- The statements for meets are symmetric. They give part 1.

*Sublattice.* Let $\nu_1, \nu_2 \in \mathcal E(P)$ and $\nu = \nu_1 \vee \nu_2$, a matching by assumption. We show $(T\nu)(f) = \nu(f)$ for every firm $f$.

- Suppose $(T\nu)(f) \ne \nu(f)$, and say $\nu(f) = \nu_1(f)$, which is weakly preferred to $\nu_2(f)$.
- For $w \in \nu_1(f)$, individual rationality gives $f \in \mathrm{Ch}(\nu_1(w) \cup \{f\}, P(w))$, and $\nu_1(w)$ is weakly preferred to $\nu(w)$. So strong substitutability gives $w \in U(f, \nu)$. Thus $\nu(f) \subseteq U(f, \nu)$, and $(T\nu)(f) \not\subseteq \nu(f)$.
- Let $w \in (T\nu)(f) \setminus \nu(f)$. Substitutability gives $w \in \mathrm{Ch}(\nu_1(f) \cup \{w\}, P(f))$, and strong substitutability then gives the same with $\nu_2(f)$. So $f \in V(w, \nu_i)$ for both $i$.
- Also $w \in U(f, \nu)$, so $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$. Let $i$ be such that $\nu(w) = \nu_i(w)$. As $w \notin \nu(f)$ and $\nu$ is a matching, $f \notin \nu_i(w)$. Then $\nu_i(w) \cup \{f\} \subseteq V(w, \nu_i)$ contains a set better than $\nu_i(w) = \mathrm{Ch}(V(w, \nu_i), P(w))$, a contradiction.
- Exchanging firms and workers reverses $\le$ and turns $\vee$ into $\wedge$, so the same argument covers a worker of the meet. It does not cover a worker of the join, or the image of that case under the exchange, a firm of the meet.

Granting those two cases, $T\nu = \nu$, so $\nu \in \mathcal E(P)$, and the join of $\nu_1, \nu_2$ in $\mathcal E(P)$ is their join among all pre-matchings, and the same holds for meets. Each $R(a)$ is a total order, so the pre-matchings under $\le$ are a product of chains, with the workers' chains reversed, and $\vee$, $\wedge$ are its componentwise join and meet. A product of chains is distributive, and so is each of its sublattices.

*Isomorphism.* If $\psi\nu = \psi\nu'$ for $\nu, \nu' \in \mathcal E(P)$, then $T\nu = T\nu'$, so $\nu = \nu'$. So $\psi$ is one-to-one on $\mathcal E(P)$. A one-to-one lattice homomorphism is an isomorphism onto its image, which is closed under $\sqcup$ and $\sqcap$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 9.1, Remark 9.1 (p. 250), Section 9.2, Remark 9.5 (p. 251), Section 9.4.2, Theorem 9.11, and Section 14.3, Lemma 14.4 and the proof of Theorem 9.11 (not read; unverified).
