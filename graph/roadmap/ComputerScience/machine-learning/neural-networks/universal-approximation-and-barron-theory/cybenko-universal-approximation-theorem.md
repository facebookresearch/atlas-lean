# Cybenko's universal approximation theorem

Let $n \ge 1$ be an integer, let
$I_n = [0, 1]^n \subseteq \mathbb{R}^n$ be the unit cube with its Borel $\sigma$-algebra, and write
$y^\top x = \sum_{i=1}^{n} y_i x_i$. A function $\sigma : \mathbb{R} \to \mathbb{R}$ is sigmoidal
when $\sigma(t) \to 1$ as $t \to +\infty$ and $\sigma(t) \to 0$ as $t \to -\infty$. It is
discriminatory on $I_n$ when every finite signed Borel measure $\mu$ on $I_n$ with the following
property is the zero measure: for all $y \in \mathbb{R}^n$ and $\theta \in \mathbb{R}$, the ridge
function $x \mapsto \sigma(y^\top x + \theta)$ is integrable with respect to the total variation
$|\mu|$ of $\mu$, and $\int_{I_n} \sigma(y^\top x + \theta) \, d\mu(x) = 0$. A finite
single-hidden-layer superposition of $\sigma$ is a function $G : I_n \to \mathbb{R}$ for which there
are an integer $N \ge 1$, real numbers $\alpha_1, \dots, \alpha_N$ and $\theta_1, \dots, \theta_N$,
and vectors $y_1, \dots, y_N \in \mathbb{R}^n$ such that
$G(x) = \sum_{j=1}^{N} \alpha_j \, \sigma(y_j^\top x + \theta_j)$ for every $x \in I_n$. Then:

1. **Discriminatory criterion.** If $\sigma$ is continuous and discriminatory on $I_n$, then for
   every continuous function $f : I_n \to \mathbb{R}$ and every $\varepsilon > 0$ there is a finite
   single-hidden-layer superposition $G$ of $\sigma$ with $|f(x) - G(x)| < \varepsilon$ for every
   $x \in I_n$. In other words, these superpositions are dense in $C(I_n)$ for the uniform norm
   $\|g\|_\infty = \sup_{x \in I_n} |g(x)|$.
2. **Sigmoidal activations.** Every sigmoidal function $\sigma$ that is Borel measurable and
   bounded (there is a real $C$ with $|\sigma(t)| \le C$ for every real $t$) is discriminatory on
   $I_n$.
3. **Continuous sigmoidal activations.** If $\sigma$ is continuous and sigmoidal, then for every
   continuous function $f : I_n \to \mathbb{R}$ and every $\varepsilon > 0$ there is a finite
   single-hidden-layer superposition $G$ of $\sigma$ with $|f(x) - G(x)| < \varepsilon$ for every
   $x \in I_n$.

## Background

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md): extension from continuous sigmoidal activations to all continuous non-polynomial activations

## Sources

- [G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Mathematics of Control, Signals, and Systems 2(4) (1989), 303–314 (Lemma 1, Theorem 1 and Theorem 2)](<https://doi.org/10.1007/BF02551274>) (not read; unverified).
