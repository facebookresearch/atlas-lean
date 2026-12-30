# Fourier entropy–influence conjecture

This node is a conjecture, still to be broken down. Friedgut and Kalai posed it; its sources
state it as a question and give no proof of it.

**Conjecture** (Friedgut–Kalai). There is a real number $C$ such that for every
$n \in \mathbb{N}$ and every function $f : \{-1, 1\}^n \to \{-1, 1\}$,

$$H[\hat f^2] \le C \cdot \mathrm{I}[f].$$

Here $H[\hat f^2] = \sum_{S \subseteq \{0, \dots, n-1\}} \hat f(S)^2 \log_2 (1 / \hat f(S)^2)$ is the
Fourier entropy of $f$, with logarithms to base $2$ and a term with $\hat f(S) = 0$ read as $0$;
$\hat f(S)$ is the Fourier coefficient of $f$ at $S$, the average of $f \chi_S$ over the cube with
its uniform measure; and $\mathrm{I}[f] = \sum_{i=0}^{n-1} \mathrm{Inf}_i[f]$ is the total
influence, with $\mathrm{Inf}_i[f] = \mathbb{E}_x\big[\big((f(x) - f(x^{\oplus i})) / 2\big)^2\big]$
for $x$ uniform on the cube. The one constant $C$ serves every $n$ and every $f$.

This is the formulation of O'Donnell, Wright and Zhou, for functions with values $\pm 1$.

## Expansion

The [symmetric case with constant $12.04$](fei-symmetric-functions.md) is Theorem 1 of O’Donnell, Wright, and Zhou (§1.3). Its proof splits the entropy as in §3, equation (1), and applies the [within-level bound](symmetric-within-level-entropy-bound.md) and the [level-entropy bound](spectral-level-entropy-bound.md). The within-level argument uses the noise-stability estimate for derivatives of symmetric functions (Theorem 6, based on Lemma 1, §3.1). The level-entropy argument uses the positive-integer entropy bound (Proposition 1, §3.2) and the [nonconstant Fourier mass bound](nonconstant-fourier-mass-influence.md), whose proof uses cube edge isoperimetry.

The $d$-part-symmetric case, with constant $12.04+\log_2 d$ (Theorem 2, §1.3), calls for the Fourier entropy decomposition by blockwise degrees and the two bounds in §3.3: the one-block estimate by restriction (Theorem 7) and the entropy bound for the vector of blockwise degrees (Theorem 8, using Proposition 3 and Lemma 2).

The read-once decision-tree case, with constant $4.88$ (Theorem 3, §1.3), calls for the influence and entropy recursions at a root query (§4, equations (10) and (13)) and the scalar inequality for the two subtree means used in the induction (Lemma 3, §4).

These bounds concern restricted classes of functions. The unrestricted statement remains a conjecture.

## Depends on

- [Boolean cube](../fourier-analysis-on-the-boolean-cube/bool-cube.md), for the domain $\{-1, 1\}^n$
- [Fourier entropy of a Boolean function](fourier-entropy.md), for $H[\hat f^2]$
- [Total influence on the Boolean cube](../influences-and-the-noise-operator-on-the-boolean/bool-total-influence.md), for $\mathrm{I}[f]$

## Proof depends on

Nothing: the page states a conjecture, which its sources pose without a proof.

## Sources

- R. O'Donnell, J. Wright and Y. Zhou, "The Fourier Entropy–Influence Conjecture for certain
  classes of Boolean functions", in *Automata, Languages and Programming (ICALP 2011), Part I*,
  Springer, 2011; author version <https://www.cs.cmu.edu/~odonnell/papers/fei.pdf>: §1 (the
  conjecture for $f : \{-1, 1\}^n \to \{-1, 1\}$, attributed to Friedgut and Kalai, 1996), §2.1
  (Fourier entropy, influence $\mathrm{Inf}_i[f] = \mathbb{E}[(D_i f)^2]$ and total influence, under
  the uniform distribution) and §1.3 (Theorems 1–3).
- E. Friedgut and G. Kalai, "Every monotone graph property has a sharp threshold", *Proc. Amer.
  Math. Soc.* 124(10) (1996), 2993–3002: §5, p. 2999, the unnumbered conjecture, stated there for
  functions to $\{0, 1\}$ (the original question).
- E. Kelman, G. Kindler, N. Lifshitz, D. Minzer and M. Safra, "Towards a proof of the
  Fourier–entropy conjecture?", in *Proceedings of the 61st Annual IEEE Symposium on Foundations
  of Computer Science (FOCS 2020)*, 247–258, <https://doi.org/10.1109/FOCS46700.2020.00032>;
  arXiv:1911.10579v2, §1.1, p. 3 (the conjecture of Friedgut and Kalai).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Definitions 2.17 and 2.27 and Theorem 2.38 (influence and total influence).
- Found through the Left to Solve list of open problems:
  <https://lefttosolve.com/p/wpc-entropy-influence-conjecture>.
