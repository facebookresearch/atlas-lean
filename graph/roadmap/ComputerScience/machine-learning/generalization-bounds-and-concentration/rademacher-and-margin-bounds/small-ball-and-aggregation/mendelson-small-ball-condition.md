# Mendelson's small-ball condition

A function class satisfies Mendelson's small-ball condition if every nonzero difference $f - g$ puts at least constant probability mass $\eta > 0$ at or above a constant fraction $\kappa > 0$ of its $L^2(P)$ norm, requiring no upper tail decay or boundedness.

Let $(\mathcal{X}, P)$ be a probability space and let $\mathcal{F} \subseteq L^2(P)$ be a class of square-integrable real-valued functions. Given constants $\kappa > 0$ and $\eta \in (0, 1]$, the class $\mathcal{F}$ satisfies the **$(\,\kappa, \eta\,)$-small-ball condition** (Mendelson Assumption 3.1) for the difference class $\mathcal{F} - \mathcal{F}$ if for all $f, g \in \mathcal{F}$,

$$
\mathbb{P}_{X \sim P}\bigl(|f(X) - g(X)| \ge \kappa \|f - g\|_{L^2(P)}\bigr) \ge \eta.
$$

Equivalently, for $\mathcal{H} = \mathcal{F} - \mathcal{F}$, the uniform small-ball function $Q_{\mathcal{H}}(u) = \inf_{h \in \mathcal{H} \setminus \{0\}} \mathbb{P}(|h(X)| \ge u \|h\|_{L^2(P)})$ obeys $Q_{\mathcal{H}}(\kappa) \ge \eta$. By the Paley–Zygmund inequality, any class satisfying an $L_q$–$L_2$ norm equivalence $\|h\|_{L^q(P)} \le L \|h\|_{L^2(P)}$ for some $q > 2$ satisfies the small-ball condition with constants depending only on $L$ and $q$, without exponential moments.

## Expansion

Statement prerequisites:

- [The Paley–Zygmund inequality](../../../../../Probability/concentration-inequalities/paley-zygmund.md)

Proof prerequisites:

- [The Paley–Zygmund inequality](../../../../../Probability/concentration-inequalities/paley-zygmund.md)

## Sources

- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Assumption 3.1 and Section 4. <https://doi.org/10.1145/2699439>
- V. Koltchinskii and S. Mendelson, *Bounding the smallest singular value of a random matrix without concentration*, International Mathematics Research Notices 2015(23) (2015), 12991–13008, Section 2. <https://doi.org/10.1093/imrn/rnv096>
