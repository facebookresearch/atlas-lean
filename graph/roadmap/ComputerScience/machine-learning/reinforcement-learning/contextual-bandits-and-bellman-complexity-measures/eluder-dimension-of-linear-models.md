# Eluder dimension of linear models

Let $\mathcal{X}$ be a set, let $p$ be a natural number, let $C_\theta$ and $C_\phi$ be real numbers, let $\phi : \mathcal{X} \to \mathbb{R}^p$ satisfy $\lVert \phi(x) \rVert_2 \le C_\phi$ for every $x \in \mathcal{X}$, and let $\mathcal{F}$ be a set of functions on $\mathcal{X}$ each of which is $f(x) = \theta\phi(x)$ for some $\theta \in \mathbb{R}^{1 \times p}$ with $\lVert \theta \rVert_2 \le C_\theta$, where $\lVert \theta \rVert_2$ is the Euclidean norm of the row $\theta$. Then for every $\varepsilon > 0$ the [eluder dimension](eluder-dimension.md) of $\mathcal{F}$ is finite and satisfies

$$
\dim_E(\mathcal{F}, \varepsilon)
  \le 3p \, \frac{e}{e - 1} \log\Big[\Big(1 + \Big(\frac{2C_\phi C_\theta}{\varepsilon}\Big)^2\Big) 3\Big] + 1,
$$

where $e$ is Euler's number and $\log$ is the natural logarithm. No sign is assumed on $C_\phi$ and $C_\theta$: when one is negative, $\mathcal{X}$ or $\mathcal{F}$ is empty and the bound holds as well. The case $p = 0$ is included. The class of the source, all the functions $\theta\phi(x)$ with $\lVert \theta \rVert_2 \le C_\theta$, is the case where $\mathcal{F}$ is the whole class, with $p \ge 1$.

## Remarks

*The source.* Osband and Van Roy state: "Proposition 2 (Eluder dimension for linear functions). Let $\mathcal{F} = \{f
\mid f(x) = \theta\phi(x) \text{ for } \theta \in \mathbb{R}^{n \times p}, \phi \in \mathbb{R}^p, \lVert\theta\rVert_2
\le C_\theta, \lVert\phi\rVert_2 \le C_\phi\}$ then $\forall \mathcal{X}$: $\dim_E(\mathcal{F}, \epsilon) \le p(4n-1)
\frac{e}{e-1} \log\Big[\Big(1 + \Big(\frac{2C_\phi C_\theta}{\epsilon}\Big)^2\Big) (4n-1)\Big] + 1 = \tilde O(np)$"
(Section 4.1, p. 5). Their proof writes "$\phi_k = \phi(x_k)$" (Appendix C.2, p. 11). They "extend the existing notion
of eluder dimension for real-valued functions [19] to vector-valued functions" (Section 4, p. 4), where [19] is Russo
and Van Roy's NIPS 2013 paper "Eluder dimension and the sample complexity of optimistic exploration", and define: "We
will say that $x \in \mathcal{X}$ is $(\mathcal{F}, \epsilon)$-dependent on $\{x_1, ..., x_n\} \subseteq \mathcal{X}$
$\iff$ $\forall f, \tilde f \in \mathcal{F}$, $\sum_{i=1}^n \lVert f(x_i) - \tilde f(x_i) \rVert_2^2 \le \epsilon^2
\implies \lVert f(x) - \tilde f(x) \rVert_2 \le \epsilon$" (Definition 2, p. 4) and "The eluder dimension
$\dim_E(\mathcal{F}, \epsilon)$ is the length of the longest possible sequence of elements in $\mathcal{X}$ such that
for some $\epsilon' \ge \epsilon$ every element is $(\mathcal{F}, \epsilon')$-independent of its predecessors"
(Definition 3, p. 5). The statement above, for $\mathcal{F}$ the whole class with $p \ge 1$, is their case $n = 1$, where $\theta \in \mathbb{R}^{1 \times p}$ and $4n -
1 = 3$.

*Russo and Van Roy.* They state: "Example 7. Linear Models: Consider the case of a $d$-dimensional linear model
$f_\rho(a) := \langle \phi(a), \rho \rangle$. Fix $\gamma = \sup_{a \in \mathcal{A}} \lVert \phi(a) \rVert$ and $s =
\sup_{\rho \in \Theta} \lVert \rho \rVert$. Then, $\dim_E(\mathcal{F}, \epsilon) = O(d \log(1/\epsilon))$ and
$\dim_K(\mathcal{F}) = O(d)$." (Section 7.2, p. 20), after "For each of these examples, a bound on $\dim_E(\mathcal{F},
\epsilon)$ is provided in the appendix" (p. 20). The appendix states: "Proposition 11. Suppose $\Theta \subset
\mathbb{R}^d$ and $f_\theta(a) = \theta^T \phi(a)$. Assume there exist constants $\gamma$, and $S$, such that for all $a
\in \mathcal{A}$ and $\rho \in \Theta$, $\lVert \rho \rVert_2 \le S$, and $\lVert \phi(a) \rVert_2 \le \gamma$. Then
$\dim_E(\mathcal{F}, \epsilon) \le 3d \frac{e}{e-1} \ln\{3 + 3 (\frac{2S}{\epsilon})^2\} + 1$." (Appendix C.2, p. 27).

*The printed bound of Russo and Van Roy.* Proposition 11 as printed has $2S/\epsilon$, without the factor $\gamma$. Its
proof sets "$\alpha_0 = (\frac{\gamma^2}{\lambda}) = (\frac{2S\gamma}{\epsilon'})^2$" and ends: "The claim follows by
plugging in $\alpha = \alpha_0$ and $x = 1/2$" (p. 27). Osband and Van Roy state the bound with the factor $2C_\phi
C_\theta/\epsilon$.

*The two classes.* Russo and Van Roy take a set $\Theta \subset \mathbb{R}^d$ of parameters with $\lVert \rho \rVert_2
\le S$ for $\rho \in \Theta$, and real values $\theta^T \phi(a)$. Osband and Van Roy take every $\theta \in
\mathbb{R}^{n \times p}$ with $\lVert \theta \rVert_2 \le C_\theta$, and values in $\mathbb{R}^n$.

## Sources

- I. Osband, B. Van Roy, "Model-based Reinforcement Learning and the Eluder Dimension", Advances in Neural Information
  Processing Systems 27 (NIPS 2014), arXiv:1406.1853 (version 2, whose page numbers are given), Section 4, Definitions 2
  and 3 (pp. 4–5), Section 4.1, Proposition 2 (p. 5), and Appendix C.2 (p. 11).
- D. Russo, B. Van Roy, "Learning to Optimize via Posterior Sampling", Mathematics of Operations Research 39 (2014),
  arXiv:1301.2609 (version 5, whose page numbers are given), Section 7.2, Example 7 (p. 20), and Appendix C.2,
  Proposition 11 and its proof (p. 27).
