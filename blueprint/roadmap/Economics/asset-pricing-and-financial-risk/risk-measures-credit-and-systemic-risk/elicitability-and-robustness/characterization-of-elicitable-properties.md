# Characterization of elicitable properties

Let $(\mathcal{Y}, \mathcal{A}, \mu)$ be a separable finite measure space. Let $\Delta$ be either the set of bounded $\mu$-densities $\{ h \in L^\infty(\mu) : h \ge 0,\ E_\mu h = 1 \}$ or the set of those bounded densities that are bounded below by some $\varepsilon > 0$, and let $\mathcal{P}(\Delta) = \{ h \, d\mu : h \in \Delta \}$, a convex set of probability measures. Write $\mathcal{P}(\Delta_1)$ for $\mathcal{P}(\Delta)$ with the metric $\|h_1 \, d\mu - h_2 \, d\mu\| = \|h_1 - h_2\|_{L^1(\mu)}$, the total variation distance. A property $T : \mathcal{P}(\Delta) \to \mathbb{R}$ is *strictly locally non-constant* if for every $t$ in the interior of $\operatorname{im} T$, every $\varepsilon > 0$ and every $P$ with $T(P) = t$ there are $P_-, P_+ \in \mathcal{P}(\Delta)$ with $T(P_-) < t < T(P_+)$ and $\|P - P_\pm\|_{L^\infty(\mu)} \le \varepsilon$, distances measured between densities. Scoring and identification functions are as in [Elicitable functionals](elicitable-functionals.md).

**Theorem.** Let $T : \mathcal{P}(\Delta_1) \to \mathbb{R}$ be continuous and strictly locally non-constant. The following are equivalent:

1. for every $t \in \operatorname{im} T$, the level set $\{T = t\}$ is convex;
2. for every $t \in \operatorname{im} T$, the sets $\{T < t\}$ and $\{T > t\}$ are convex;
3. $T$ is identifiable and has a bounded identification function;
4. $T$ is elicitable;
5. there is a non-negative, measurable, locally Lipschitz continuous scoring function that is $\mathcal{P}(\Delta)$-order sensitive for $T$.

Moreover, if $T$ is elicitable, there is a measurable oriented identification function $V^* : \operatorname{im} T \times \mathcal{Y} \to \mathbb{R}$ with $\|V^*(t, \cdot)\|_{L^\infty(\mu)} = 1$ for Lebesgue-almost every $t \in \operatorname{im} T$, such that every measurable, locally Lipschitz continuous scoring function $S$ on $\operatorname{im} T \times \mathcal{Y}$ that is $\mathcal{P}(\Delta)$-order sensitive for $T$ has the form

$$
S(t, y) = \int_{t_0}^t V^*(r, y) \, w(r) \, dr + \kappa(y), \qquad t \in \operatorname{im} T,\ y \in \mathcal{Y} \setminus N,
$$

for some $t_0 \in \operatorname{im} T$, some measurable locally bounded $w \ge 0$ such that $w \, d\lambda$ charges every non-empty open set, some $\kappa$ that is $P$-integrable for every $P \in \mathcal{P}(\Delta)$, and some $\mu$-null set $N$.

Conversely, for a $\sigma$-finite measure space, a set $\mathcal{P}$ of $\mu$-absolutely continuous distributions and a property $T$ whose image is an interval, if $V$ is a measurable, locally bounded, oriented $\mathcal{P}$-identification function and $\nu = w \, d\lambda$ has a locally bounded density, then $S(t, y) = \int_{t_0}^t V(r, y) \, \nu(dr) + \kappa(y)$ is measurable and locally Lipschitz continuous, and it is $\mathcal{P}$-order sensitive for $T$ if and only if $\nu$ charges every non-empty open set.

## Depends on

- [Elicitable functionals](elicitable-functionals.md): elicitable and identifiable properties.
- [Elicitable functionals have convex level sets](elicitable-functionals-have-convex-level-sets.md): convexity of level sets, the necessary condition.

## Proof depends on

- Elicitable functionals have convex level sets, linked under Depends on: convex level sets (Theorem 2).
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md): separation of convex level sets by linear functionals, which yields the identification function (Appendix D).
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): exchanging the order of integration when the identification function is integrated into a score (Theorem 7).

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- Fundamental theorem of calculus for absolutely continuous functions, giving the form of order-sensitive scores (Corollary 9).
- Measurable selection of the separating hyperplanes as the level varies (Appendix E).

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, “Elicitation and identification of properties”, *Proceedings of the 27th Conference on Learning Theory*, PMLR 35 (2014), 482–526, <https://proceedings.mlr.press/v35/steinwart14.html>: Definition 4 and the sets (5)–(7); Theorem 7 (the converse construction); Theorem 8 (the normalized identification function $V^*$); Corollary 9 (the equivalence and the form (18) of all order-sensitive scoring functions). The null set in (18) is printed with a typographical slip, $\mu(Y) = 0$, for $\mu(N) = 0$.
- N. S. Lambert, D. M. Pennock and Y. Shoham, “Eliciting properties of probability distributions”, *Proceedings of the 9th ACM Conference on Electronic Commerce* (2008), 129–138, <https://doi.org/10.1145/1386790.1386813>: the finite-outcome case.
