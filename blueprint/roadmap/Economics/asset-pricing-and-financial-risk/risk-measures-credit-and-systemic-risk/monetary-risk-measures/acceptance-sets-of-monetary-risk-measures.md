# Acceptance sets of monetary risk measures

Let $\mathcal{X}$ be a linear space of real-valued functions on a set $\Omega$ that contains the constants, ordered pointwise, and let $\rho$ be a [monetary risk measure](monetary-and-convex-risk-measures.md) on $\mathcal{X}$ with acceptance set $\mathcal{A}_\rho = \{X : \rho(X) \le 0\}$.

**Theorem.**

1. $\rho$ is recovered from its acceptance set: $\rho(X) = \inf\{ m \in \mathbb{R} : X + m \in \mathcal{A}_\rho \}$ for every $X \in \mathcal{X}$. The set $\mathcal{A}_\rho$ contains some constant function; $\inf\{ m \in \mathbb{R} : X + m \in \mathcal{A}_\rho\} > -\infty$ for every $X \in \mathcal{X}$; and $X \in \mathcal{A}_\rho$, $Y \in \mathcal{X}$, $Y \ge X$ imply $Y \in \mathcal{A}_\rho$.
2. Conversely, let $\mathcal{A} \subseteq \mathcal{X}$ contain some constant function, satisfy $\inf\{ m \in \mathbb{R} : X + m \in \mathcal{A}\} > -\infty$ for every $X \in \mathcal{X}$, and satisfy $X \in \mathcal{A}$, $Y \in \mathcal{X}$, $Y \ge X \Rightarrow Y \in \mathcal{A}$. Then $\rho_{\mathcal{A}}(X) := \inf\{ m \in \mathbb{R} : X + m \in \mathcal{A}\}$ is a monetary risk measure. If $\mathcal{A}$ is convex then $\rho_{\mathcal{A}}$ is convex, and if $\mathcal{A}$ is a cone then $\rho_{\mathcal{A}}$ is positively homogeneous. Moreover $\mathcal{A} \subseteq \mathcal{A}_{\rho_{\mathcal{A}}}$, with equality if and only if $\mathcal{A}$ has the closure property: $X + m \in \mathcal{A}$ for all $m > 0$ implies $X \in \mathcal{A}$.
3. $\rho$ is convex if and only if $\mathcal{A}_\rho$ is convex, and $\rho$ is positively homogeneous if and only if $\mathcal{A}_\rho$ is a cone; hence $\rho$ is coherent if and only if $\mathcal{A}_\rho$ is a convex cone.
4. A coherent risk measure is normalized and subadditive, and a positively homogeneous subadditive monetary risk measure is convex.

## Depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md): monetary, convex and coherent risk measures.

## Proof depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md): the axioms; each part follows from monotonicity, cash invariance and the definitions in a few lines (CCRM Sec 3).
- [The acceptance set of a coherent risk measure](../../../../Probability/foundations/sublinear-expectations-and-model-uncertainty/coherent-risk-measures/is-coherent-acceptable-set-2.md): the coherent case of part 3, one direction.

## Sources

- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 2.1 (representation (1) by the acceptance set (2), and the closure property (3)) and Section 2.2 (Remark 2.5).
- H. Föllmer and A. Schied, “Convex and coherent risk measures”, survey written for the *Encyclopedia of Quantitative Finance*, authors’ copy of 8 October 2008: <https://www2.mathematik.hu-berlin.de/~foellmer/papers/CCRM.pdf>, Section 3 (formulas (3.1)–(3.5) and the statements after them).
