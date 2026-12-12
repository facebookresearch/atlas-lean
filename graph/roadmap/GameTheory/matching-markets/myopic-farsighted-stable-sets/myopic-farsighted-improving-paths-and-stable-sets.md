# Myopic-farsighted improving paths and stable sets

Let $M$ and $W$ be finite, nonempty, disjoint sets of men and women, $N = M \cup W$, and let each agent $i$ have a strict preference $R_i$ (complete, transitive and antisymmetric, with strict part $P_i$) over the agents of the other side and $i$ himself, meaning single. A subset $F \subseteq N$ of the agents is *farsighted*; the others are *myopic*. A *matching* is a map $\mu : N \to N$ with $\mu(m) \in W \cup \{m\}$, $\mu(w) \in M \cup \{w\}$ and $\mu(i) = j$ if and only if $\mu(j) = i$; it is *stable* if $\mu(i) \mathrel{R_i} i$ for every agent and no pair $(m, w)$ has $w \mathrel{P_m} \mu(m)$ and $m \mathrel{P_w} \mu(w)$.

For a matched pair $(m, w)$ of $\mu$, $\mu - (m, w)$ is the matching in which they become single and nothing else changes; for an unmatched pair, $\mu + (m, w)$ is the matching in which they marry, their partners at $\mu$ become single, and nothing else changes. For matchings $\mu \ne \mu'$, a *myopic-farsighted improving path* from $\mu$ to $\mu'$ is a finite list $\mu_1 = \mu, \mu_2, \dots, \mu_L = \mu'$ such that for each $l < L$ one of the following holds:

- $\mu_{l+1} = \mu_l - (m, w)$, and some $i \in \{m, w\}$ is either myopic with $\mu_{l+1}(i) \mathrel{P_i} \mu_l(i)$ or farsighted with $\mu'(i) \mathrel{P_i} \mu_l(i)$;
- $\mu_{l+1} = \mu_l + (m, w)$, and each $i \in \{m, w\}$ is either myopic with $\mu_{l+1}(i) \mathrel{P_i} \mu_l(i)$ or farsighted with $\mu'(i) \mathrel{P_i} \mu_l(i)$.

Write $\mu \to \mu'$ if such a path exists. A set $V$ of matchings is a *myopic-farsighted stable set* if it is *internally stable*, with no $\mu, \mu' \in V$ such that $\mu \to \mu'$, and *externally stable*: for every matching $\mu \notin V$ there is $\mu' \in V$ with $\mu \to \mu'$.

## Expansion

Statement prerequisites:

None: the model uses only finite sets, strict orders and finite sequences of matchings.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Battal Doğan and Lars Ehlers, "Existence of myopic-farsighted stable sets in matching markets", Econometrica (2026), Section 2 (model, improving paths, internal and external stability); read in the authors' accepted manuscript. <https://doi.org/10.3982/ECTA24060>
