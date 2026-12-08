# Essential minimum and absolute minimum of a subvariety

For an irreducible closed subvariety $Y$ of a projective arithmetic variety equipped with a Hermitian line bundle $\overline{L}$, the essential minimum $\mu^{\mathrm{ess}}_{\overline{L}}(Y)$ is the infimum of height thresholds above which algebraic points of $Y$ are Zariski-dense, lying above the absolute minimum $\mu^{\inf}_{\overline{L}}(Y)$.

**Definition (Essential minimum and absolute minimum).** Let $K$ be a number field, let $X$ be a projective variety over $K$ with a proper flat integral model $\mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$, and let $\overline{L}$ be a Hermitian line bundle on $\mathcal{X}$ (or an integrable adelically metrized line bundle on $X$) with ample generic fiber $L_K$. For any closed point $x \in X(\overline{K})$ with Zariski closure $\overline{\{x\}}$ in $\mathcal{X}$, let

$$
h_{\overline{L}}(x) := \frac{h_{\overline{L}}(\overline{\{x\}})}{[\kappa(x) : \mathbb{Q}]} \in \mathbb{R}
$$

be the normalized Arakelov height of $x$ (which is invariant under Galois conjugation and extension of $K$). For any irreducible closed subvariety $Y \subseteq X_{\overline{K}}$ of dimension $d \ge 0$:

1. the **absolute minimum** of $Y$ with respect to $\overline{L}$ is

$$
\mu^{\inf}_{\overline{L}}(Y) := \inf_{x \in Y(\overline{K})} h_{\overline{L}}(x) \in \mathbb{R} \cup \{-\infty\};
$$

2. the **essential minimum** of $Y$ with respect to $\overline{L}$ is

$$
\mu^{\mathrm{ess}}_{\overline{L}}(Y) := \sup_{\substack{Z \subsetneq Y \\ Z \text{ closed}}} \inf_{x \in (Y \setminus Z)(\overline{K})} h_{\overline{L}}(x) = \inf\Bigl\{\theta \in \mathbb{R} \;:\; \{x \in Y(\overline{K}) : h_{\overline{L}}(x) \le \theta\} \text{ is Zariski-dense in } Y\Bigr\}.
$$

Always $\mu^{\inf}_{\overline{L}}(Y) \le \mu^{\mathrm{ess}}_{\overline{L}}(Y)$, and when $\overline{L}$ is relatively semipositive and ample on the generic fiber, both minima are finite real numbers.

## Depends on

- [Height of a cycle](../../../arakelov-geometry/height-of-a-cycle.md)
- [Positivity of hermitian line bundles](../../../arakelov-geometry/positivity-of-hermitian-line-bundles.md)

## Proof depends on

- [Height of a cycle](../../../arakelov-geometry/height-of-a-cycle.md)

## Sources

- Shou-Wu Zhang, *Positive line bundles on arithmetic varieties*, Journal of the American Mathematical Society 8 (1995), no. 1, 187–221, §5, <https://doi.org/10.1090/S0894-0347-1995-1254133-7>.
- Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4, Cambridge University Press, 2006, Chapter 4, <https://doi.org/10.1017/CBO9780511542879>.
