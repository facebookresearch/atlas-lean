# Systemic risk measures via acceptance sets

Let $(\Omega, \mathcal{F}, P)$ be a probability space and let $L^0(\mathbb{R}^N)$ be the space of random vectors $\mathbf{X} = (X_1, \dots, X_N)$, where $X_n$ is the profit or loss of institution $n$ at a fixed horizon; order $L^0(\mathbb{R}^N)$ by a relation $\succeq$ making it a vector lattice, for example componentwise almost-sure inequality. A set $\mathcal{A} \subseteq L^0(\mathbb{R}^N)$ is *$\succeq$-monotone* if $\mathbf{X}_1 \in \mathcal{A}$ and $\mathbf{X}_2 \succeq \mathbf{X}_1$ imply $\mathbf{X}_2 \in \mathcal{A}$.

Fix a set $\mathcal{C} \subseteq L^0(\mathbb{R}^N)$ of admissible vectors, a map $\pi : \mathcal{C} \to \mathbb{R}$ giving the cost of each $\mathbf{Y} \in \mathcal{C}$, and for each $\mathbf{Y} \in \mathcal{C}$ a set $\mathcal{A}^{\mathbf{Y}} \subseteq L^0(\mathbb{R}^N)$ of risk vectors acceptable given $\mathbf{Y}$. The *systemic risk measure* associated with these data is the map $\rho : L^0(\mathbb{R}^N) \to [-\infty, \infty]$,

$$
\rho(\mathbf{X}) = \inf\{ \pi(\mathbf{Y}) : \mathbf{Y} \in \mathcal{C},\ \mathbf{X} \in \mathcal{A}^{\mathbf{Y}} \}.
$$

It is *quasi-convex* (respectively *convex*) if it is $\succeq$-monotone decreasing and quasi-convex (respectively convex on $\{\rho < \infty\}$).

**Theorem.** Consider the conditions

- (P1) every $\mathcal{A}^{\mathbf{Y}}$ is $\succeq$-monotone;
- (P3a) for all $\mathbf{Y}_1, \mathbf{Y}_2 \in \mathcal{C}$, $\mathbf{X}_1 \in \mathcal{A}^{\mathbf{Y}_1}$, $\mathbf{X}_2 \in \mathcal{A}^{\mathbf{Y}_2}$ and $\lambda \in [0, 1]$, one has $\lambda \mathbf{X}_1 + (1 - \lambda) \mathbf{X}_2$ $\in \mathcal{A}^{\lambda \mathbf{Y}_1 + (1 - \lambda) \mathbf{Y}_2}$;
- (P2a) the same with $\lambda \mathbf{X}_1 + (1 - \lambda) \mathbf{X}_2$ $\in \mathcal{A}^{\alpha \mathbf{Y}_1 + (1 - \alpha) \mathbf{Y}_2}$ for some $\alpha \in [0, 1]$.

1. Under (P1), (P2a), convexity of $\mathcal{C}$ and quasi-convexity of $\pi$, $\rho$ is a quasi-convex systemic risk measure; under (P1), (P3a), convexity of $\mathcal{C}$ and convexity of $\pi$, it is a convex systemic risk measure.
2. Let $\mathbb{A} \subseteq L^0(\mathbb{R})$ be monotone and convex, and let $\Lambda : L^0(\mathbb{R}^N) \times \mathcal{C} \to L^0(\mathbb{R})$ be concave with $\Lambda(\cdot, \mathbf{Y})$ $\succeq$-increasing for every $\mathbf{Y}$. Then $\mathcal{A}^{\mathbf{Y}}$ $= \{ \mathbf{Z} : \Lambda(\mathbf{Z}, \mathbf{Y}) \in \mathbb{A} \}$ satisfies (P1) and (P3a), so

    $$
    \rho(\mathbf{X}) = \inf\{ \pi(\mathbf{Y}) : \mathbf{Y} \in \mathcal{C},\ \Lambda(\mathbf{X}, \mathbf{Y}) \in \mathbb{A} \}
    $$

    is quasi-convex when $\mathcal{C}$ is convex and $\pi$ quasi-convex, and convex when $\mathcal{C}$ is convex and $\pi$ convex. This covers both orders of operation: first aggregate and then add capital, $\Lambda(\mathbf{Z}, \mathbf{Y})$ $= \Lambda_1(\mathbf{Z}) + \Lambda_2(\mathbf{Y})$, and first add capital and then aggregate, $\Lambda(\mathbf{Z}, \mathbf{Y}) = \Lambda_1(\mathbf{Z} + \mathbf{Y})$, for an increasing concave $\Lambda_1$ and a concave $\Lambda_2$.

With $\mathcal{C} \subseteq \{ \mathbf{Y} : \sum_n Y_n \in \mathbb{R} \}$ and $\pi(\mathbf{Y}) = \sum_n Y_n$, the measure is the least total cash that secures the system when its split among the institutions may depend on the realized scenario; with $\mathcal{C} = \mathbb{R}^N$ the split is fixed in advance. Measures of the form $\eta(\Lambda(\mathbf{X}))$, a univariate monetary risk measure $\eta$ with acceptance set $\mathbb{A}$ applied to an aggregate $\Lambda(\mathbf{X})$, are the case of aggregation followed by adding cash, $\rho(\mathbf{X})$ $= \inf\{ m \in \mathbb{R} : \Lambda(\mathbf{X}) + m \in \mathbb{A} \}$.

## Depends on

- [Acceptance sets of monetary risk measures](../monetary-risk-measures/acceptance-sets-of-monetary-risk-measures.md): acceptance sets and their risk measures.

## Proof depends on

- The proof uses only the definitions on this page. Each lemma is checked directly from the properties (P1)–(P6) of the acceptance family.

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “A unified approach to systemic risk measures via acceptance sets”, *Mathematical Finance* 29(1) (2019), 329–367, <https://doi.org/10.1111/mafi.12170>; published version in the authors’ institutional repository: <https://air.unimi.it/bitstream/2434/548104/5/Mathematical%20Finance%20-%202018%20-%20Biagini%20-%20A%20unified%20approach%20to%20systemic%20risk%20measures%20via%20acceptance%20sets.pdf>: Section 2 (formulas (2.4)–(2.16)), Section 3 (Definitions 3.1 and 3.2, properties (P1)–(P6), Lemmas 3.3 and 3.4) and Section 4 (standing assumptions, Proposition 4.1 and Corollary 4.2).
