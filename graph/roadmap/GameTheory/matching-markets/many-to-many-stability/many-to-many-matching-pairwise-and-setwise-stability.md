# Many-to-many matching, pairwise and setwise stability

Let $W$ (workers) and $F$ (firms) be finite disjoint sets. Each worker $w$ has a strict preference $P(w)$ (a complete, antisymmetric and transitive relation, with weak version $R(w)$) over the subsets of $F$, and each firm $f$ one over the subsets of $W$. For an agent $a$ and a set $S$ of possible partners of $a$, $\mathrm{Ch}(S, P(a))$ is $a$'s most preferred subset of $S$. A *matching* $\mu$ assigns to each worker a set $\mu(w) \subseteq F$ and to each firm a set $\mu(f) \subseteq W$ with $f \in \mu(w)$ if and only if $w \in \mu(f)$; there are no quotas besides those built into preferences.

- $\mu$ is *individually rational* if $\mu(a) = \mathrm{Ch}(\mu(a), P(a))$ for every agent $a$.
- A pair $(w, f)$ with $w \notin \mu(f)$ is a *pairwise block* of $\mu$ if $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$ and $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$; $\mu$ is *pairwise stable* if it is individually rational and has no pairwise block.
- A *block* of $\mu$ is a triple $\langle W', F', \mu' \rangle$ with $W' \subseteq W$, $F' \subseteq F$, $W' \cup F' \ne \emptyset$ and $\mu'$ a matching, such that for every agent $s \in W' \cup F'$, $\mu'(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{R(s)} \mu(s)$, with $\mu'(s) \mathrel{P(s)} \mu(s)$ for some $s \in W' \cup F'$; $\mu$ is a *core* matching if it has no block.
- A *setwise block* of $\mu$ is a triple $\langle W', F', \mu' \rangle$ as above but with, for every $s \in W' \cup F'$: $\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$, $\mu'(s) \mathrel{P(s)} \mu(s)$ and $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$; $\mu$ is *setwise stable* if it is individually rational and has no setwise block.
- $P(a)$ is *substitutable* if for all sets $S \subseteq S'$ of possible partners of $a$ and every possible partner $b$, $b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$.

## Depends on

None: the model uses only finite sets and strict orders on their power sets.

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Definitions 3.1–3.4, 4.1 and 4.2 (Sections 3–4). <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
