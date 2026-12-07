# Cybenko's universal approximation theorem

Every continuous sigmoidal activation is discriminatory on $[0,1]^n$, and finite single-hidden-layer sums built from any continuous discriminatory activation are uniformly dense in $C([0,1]^n)$.

Let $n \ge 1$ be an integer and let $I_n = [0, 1]^n$ with the uniform norm $\|f\|_\infty = \sup_{x \in I_n} |f(x)|$ on $C(I_n)$.

1. **Discriminatory criterion.** If $\sigma : \mathbb{R} \to \mathbb{R}$ is continuous and discriminatory on $I_n$, then the span of the ridge functions $x \mapsto \sigma(y^\top x + \theta)$ ($y \in \mathbb{R}^n$, $\theta \in \mathbb{R}$) is dense in $C(I_n)$: for every $f \in C(I_n)$ and every $\varepsilon > 0$, there exist $N \ge 1$, $\alpha_j, \theta_j \in \mathbb{R}$, and $y_j \in \mathbb{R}^n$ such that

    $$
    \sup_{x \in I_n} \left| f(x) - \sum_{j=1}^{N} \alpha_j \sigma(y_j^\top x + \theta_j) \right| < \varepsilon.
    $$

2. **Sigmoidal activations.** Every bounded measurable sigmoidal function $\sigma : \mathbb{R} \to \mathbb{R}$ is discriminatory on $I_n$. In particular, every continuous sigmoidal activation satisfies the uniform density property above.

The proof of part 1 applies the Hahn–Banach separation theorem and the Riesz representation theorem for $C(I_n)^* \cong M(I_n)$. Part 2 takes the bounded limit $\sigma(\lambda(y^\top x + \theta) + \varphi)$ as $\lambda \to +\infty$ via dominated convergence to conclude that $\mu$ vanishes on all open half-spaces and hyperplanes, hence its Fourier transform vanishes identically.

## Depends on

- [Discriminatory and sigmoidal activation functions](discriminatory-function-and-cybenko-criterion.md)

## Proof depends on

- [Discriminatory and sigmoidal activation functions](discriminatory-function-and-cybenko-criterion.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Background

- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md): extension from continuous sigmoidal activations to all continuous non-polynomial activations

## Sources

- G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Mathematics of Control, Signals, and Systems 2(4) (1989), 303–314, Lemma 1, Theorem 1, and Theorem 2. <https://doi.org/10.1007/BF02551274>
