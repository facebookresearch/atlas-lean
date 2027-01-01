# Characterization of elicitable properties

Let $(\mathcal{Y}, \mathcal{A}, \mu)$ be a separable finite measure space with $\mu(\mathcal{Y}) > 0$. Let $\Delta$ be either the set of bounded $\mu$-densities $\{ h \in L^\infty(\mu) : h \ge 0,\ E_\mu h = 1 \}$ or the set of those bounded densities that are bounded below by some $\varepsilon > 0$, and let $\mathcal{P}(\Delta) = \{ h \, d\mu : h \in \Delta \}$, a convex set of probability measures. Write $\mathcal{P}(\Delta_1)$ for $\mathcal{P}(\Delta)$ with the metric $\|h_1 \, d\mu - h_2 \, d\mu\| = \|h_1 - h_2\|_{L^1(\mu)}$, the total variation distance. A property $T : \mathcal{P}(\Delta) \to \mathbb{R}$ is *strictly locally non-constant* if for every $t$ in the interior of $\operatorname{im} T$, every $\varepsilon > 0$ and every $P$ with $T(P) = t$ there are $P_-, P_+ \in \mathcal{P}(\Delta)$ with $T(P_-) < t < T(P_+)$ and $\|P - P_\pm\|_{L^\infty(\mu)} \le \varepsilon$, distances measured between densities. Scoring and identification functions are as in [Elicitable functionals](elicitable-functionals.md).

**Theorem.** Let $T : \mathcal{P}(\Delta_1) \to \mathbb{R}$ be continuous and strictly locally non-constant. The following are equivalent:

1. for every $t \in \operatorname{im} T$, the level set $\{T = t\}$ is convex;
2. for every $t \in \operatorname{im} T$, the sets $\{T < t\}$ and $\{T > t\}$ are convex;
3. $T$ is identifiable and has a bounded identification function;
4. $T$ is elicitable;
5. there is a non-negative, measurable, locally Lipschitz continuous scoring function that is $\mathcal{P}(\Delta)$-order sensitive for $T$.

Moreover, if $T$ is elicitable and not constant, there is a measurable oriented identification function $V^* : \operatorname{im} T \times \mathcal{Y} \to \mathbb{R}$ with $\|V^*(t, \cdot)\|_{L^\infty(\mu)} = 1$ for Lebesgue-almost every $t \in \operatorname{im} T$, such that every measurable, locally Lipschitz continuous scoring function $S$ on $\operatorname{im} T \times \mathcal{Y}$ that is $\mathcal{P}(\Delta)$-order sensitive for $T$ has the form

$$
S(t, y) = \int_{t_0}^t V^*(r, y) \, w(r) \, dr + \kappa(y), \qquad t \in \operatorname{im} T,\ y \in \mathcal{Y} \setminus N,
$$

for some $t_0 \in \operatorname{im} T$, some measurable locally bounded $w \ge 0$ such that $w \, d\lambda$ charges every non-empty open set, some measurable $\kappa$ that is $P$-integrable for every $P \in \mathcal{P}(\Delta)$, and some $\mu$-null set $N$.

Conversely, for a $\sigma$-finite measure space, a set $\mathcal{P}$ of $\mu$-absolutely continuous distributions and a property $T$ whose image $A = \operatorname{im} T$ is an interval with more than one point, if $V$ is a measurable, locally bounded, oriented $\mathcal{P}$-identification function and $\nu = w \, d\lambda$ has a locally bounded density, then, for a fixed $t_0 \in A$ and a measurable function $\kappa : \mathcal{Y} \to \mathbb{R}$ that is $P$-integrable for every $P \in \mathcal{P}$, $S(t, y) = \int_{t_0}^t V(r, y) \, \nu(dr) + \kappa(y)$, $(t, y) \in A \times \mathcal{Y}$, is measurable and locally Lipschitz continuous, and it is $\mathcal{P}$-order sensitive for $T$ if and only if $\nu$ charges every non-empty open set.

## Depends on

- [Elicitable functionals](elicitable-functionals.md): elicitable and identifiable properties.
- [Elicitable functionals have convex level sets](elicitable-functionals-have-convex-level-sets.md): convexity of level sets, the necessary condition.

## Proof depends on


- Elicitable functionals have convex level sets, linked under Depends on: convex level sets (Theorem 2).
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md): in Lemma 26 of Appendix D, applied in the normed span of Lemma 25 to the relative interior of one convex set, which is non-empty there, and to a convex set disjoint from that interior, followed by the closure step that extends the inequality from the interior to the whole convex set; the resulting separation (Theorem 19) gives the identification function in the proof of Theorem 8. In the space of signed measures itself the level sets have empty interior, so the separation does not apply there directly.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanging the order of integration in the proof of Theorem 7, for the integrands $\mathbf{1}_{(t_0, t]} w V$ and $\mathbf{1}_{(t_2, t_1]} V$, which are integrable for $\lambda \otimes P$, respectively $\nu \otimes P$, because they are bounded and vanish outside a set of finite measure.
- [Convex fibers and convex strict level sets](convex-fibers-and-strict-level-sets.md)
- [Order-sensitive scores elicit their target](order-sensitive-scores-elicit.md)
- [Contraction from relative to ambient interior](relative-interior-by-contraction.md)
- [The dual supremum over a bounded level slice is Lipschitz](dual-supremum-on-level-slices.md)

## Expansion

The convex-fiber equivalence supplies (1) ⇔ (2). The existing convex-level-set theorem supplies (4) ⇒ (1), and the order-sensitivity lemma supplies (5) ⇒ (4); its family is nonempty here because $\mu(\mathcal{Y})>0$ makes the constant density $1/\mu(\mathcal{Y})$ available. The remaining steps are:

- For (2) ⇒ (3), turn the strict level sets into bounded oriented identification functions via separation, including the continuity of the separating functional in the density $L^1$ norm. The relative-interior contraction supplies one step of this argument, not the separator itself.
- Make the separating hyperplanes depend measurably on the level as in Appendix E. The dual-supremum lemma supplies continuity in the functional variable only; measurability in the level, measurable selection of the normalized separators, and a jointly measurable representative of the normalized identification function remain to be established by linked results.
- For (3) ⇒ (5), construct a nonnegative, measurable, locally Lipschitz, order-sensitive score from the measurable oriented identification function. Isolate the integration, full-support criterion, and nonnegative offset in Theorem 7 and equation (14), including the converse criterion for scores constructed this way.
- Supply the fundamental theorem of calculus for absolutely continuous functions and its application to Corollary 9: from the almost-everywhere derivative factorization, recover the representation for every report outside one common observation null set, with a nonnegative locally bounded weight whose measure charges every nonempty open set.

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, “Elicitation and identification of properties”, *Proceedings of the 27th Conference on Learning Theory*, PMLR 35 (2014), 482–526, <https://proceedings.mlr.press/v35/steinwart14.html>: Definition 4 and the sets (5)–(7); Theorem 7 (the converse construction); Theorem 8 (the normalized identification function $V^*$); Corollary 9 (the equivalence and the form (18) of all order-sensitive scoring functions). This page writes the null-set condition in (18) as $\mu(N) = 0$.
- N. S. Lambert, D. M. Pennock and Y. Shoham, “Eliciting properties of probability distributions”, *Proceedings of the 9th ACM Conference on Electronic Commerce* (2008), 129–138, <https://doi.org/10.1145/1386790.1386813>: the finite-outcome case.
