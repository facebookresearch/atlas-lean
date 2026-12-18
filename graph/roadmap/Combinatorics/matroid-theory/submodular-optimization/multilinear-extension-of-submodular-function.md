# Multilinear extension of a submodular function

The multilinear extension lifts a submodular set function $f : 2^E \to \mathbb{R}$ to the unit cube $[0, 1]^E$ by taking the expected value of $f(R)$ when each element $e \in E$ is included independently with probability $x_e$.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be a submodular set function (Chekuri–Vondrák–Zenklusen, §I-A). Its **multilinear extension** $F : [0, 1]^E \to \mathbb{R}$ is defined by

$$
F(x) = \mathbb{E}_{R \sim x}[f(R)] = \sum_{S \subseteq E} f(S) \prod_{e \in S} x_e \prod_{e \in E \setminus S} (1 - x_e),
$$

where $R \subseteq E$ is a random subset containing each element $e \in E$ independently with probability $x_e \in [0, 1]$.

For every subset $S \subseteq E$, $F(\chi^S) = f(S)$, and $F$ is the unique multilinear polynomial on $\mathbb{R}^E$ (of degree at most $1$ in each coordinate $x_e$) agreeing with $f$ on $\{0, 1\}^E$. Unlike the Lovász extension, $F$ is smooth ($C^\infty$) on $[0, 1]^E$, with first partial derivatives

$$
\frac{\partial F}{\partial x_i}(x) = \mathbb{E}_{R \sim x}\bigl[ f(R \cup \{i\}) - f(R \setminus \{i\}) \bigr] \qquad (i \in E).
$$

## Depends on

- [Submodular set function](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)
- [Multilinear extension](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/multilinear-extension.md)

## Proof depends on

None.

## Sources

- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766, §3.1, <https://doi.org/10.1137/080733991>
- J. Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC)*, 2008, 67–74, <https://doi.org/10.1145/1374376.1374389>
