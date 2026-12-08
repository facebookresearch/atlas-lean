# The priors whose beliefs determine preferences are finitely shy

Let $\Theta$ be a [private-values type space](private-values-type-spaces-and-common-priors.md), let $\mathcal P$ be a convex set of priors on $\Theta$, and let $M$ be the vector space of signed measures spanned by $\mathcal P$, with a topology such that

1. $(p, p') \mapsto p + p'$ and $(\alpha, p) \mapsto \alpha p$ are continuous for $p, p' \in \mathcal P$ and $\alpha \in \mathbb{R}$; and
2. a set $A \subseteq \mathbb{R}$ is Borel if and only if $\{\alpha p + (1 - \alpha) p' : \alpha \in A\}$ is a Borel subset of $M$ for every pair $p, p' \in \mathcal P$,

and in which $\mathcal P$ is completely metrizable. Suppose that $\mathcal P$ contains at least one prior that is not a [BDP prior](beliefs-determine-preferences-priors.md) for bidder $i$ and that the set $\mathcal B$ of BDP priors for bidder $i$ in $\mathcal P$ is universally measurable. Then $\mathcal B$ is [finitely shy](finitely-shy-sets.md) in $\mathcal P$.

## Proof sketch

By [the BDP priors form a proper face](the-priors-whose-beliefs-determine-preferences-form-a-proper-face.md), $\mathcal B$ is a proper face of $\mathcal P$, and the [face lemma](a-borel-proper-face-of-a-convex-set-is-finitely-shy.md) makes it finitely shy, with the line through a BDP prior and a non-BDP prior as the one-dimensional subspace. The face lemma is stated for Borel faces; its proof uses only that each translate of $\mathcal B$ meets that line in at most one point, which holds for any face, and condition 2 gives the Borel structure on the line that it uses. The source applies the theorem to all priors on the universal private-values type space and to its finite-support priors, with topologies at least as strong as weak convergence that satisfy conditions 1 and 2 and in which they are completely metrizable, where $\mathcal B$ is Borel.

## Depends on

- [Private-values type spaces and common priors](private-values-type-spaces-and-common-priors.md)
- [Beliefs-determine-preferences priors](beliefs-determine-preferences-priors.md)
- [Finitely shy sets](finitely-shy-sets.md)

## Proof depends on

- [The priors whose beliefs determine preferences form a proper face](the-priors-whose-beliefs-determine-preferences-form-a-proper-face.md)
- [A Borel proper face of a convex set is finitely shy](a-borel-proper-face-of-a-convex-set-is-finitely-shy.md)

## Sources

- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x, Section 3.2, conditions (i)–(ii), Theorem 2 (the conclusion for $\mathcal B$) and its proof (pp. 223–224), and Remark 3 (p. 225).
