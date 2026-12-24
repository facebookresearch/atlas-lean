# VC classes have uniform convergence (upper half of the quantitative fundamental theorem)

Let $H \subseteq \{0,1\}^X$ have $\mathrm{VCdim}(H) = d < \infty$, with the measurability needed for symmetrization, under 0-1
loss. There is an absolute constant $C$ such that $H$ has the uniform convergence property with
$m^{UC}_H(\varepsilon, \delta) \le \lceil C (d + \log(2/\delta))/\varepsilon^2 \rceil$ for all $\varepsilon, \delta \in (0,1)$, including
$d = 0$. Consequently the agnostic PAC sample complexity is $O((d + \log(1/\delta))/\varepsilon^2)$ and the realizable
PAC sample complexity is $O((d \log(1/\varepsilon) + \log(1/\delta))/\varepsilon)$, as separate corollaries. The
symmetrization and Sauer–Shelah lemmas are proof prerequisites.

## Expansion

- Define the VC dimension of a class $H\subseteq\{0,1\}^X$ as the maximal size of a set $C\subseteq X$ shattered by $H$ (Shalev-Shwartz and Ben-David, 2014, §6.2, Definition 6.5, p. 70).
- Prove the Sauer-Shelah-Perles lemma: if $\operatorname{VCdim}(H)\le d<\infty$, then $\tau_H(m)\le\sum_{i=0}^d\binom mi$ for all $m$, and $\tau_H(m)\le(em/d)^d$ for $m>d+1$ (Shalev-Shwartz and Ben-David, 2014, §6.5.1, Lemma 6.10 (Sauer–Shelah–Perles) and its proof, pp. 74–75).
- Prove that $\mathbb E_{S\sim D^m}\sup_{h\in H}|L_D(h)-L_S(h)|\le\mathbb E_{S,S'\sim D^m}\sup_{h\in H}|L_{S'}(h)-L_S(h)|$ for an independent ghost sample $S'$ (Shalev-Shwartz and Ben-David, 2014, §6.5.2, proof of Theorem 6.11, p. 76).
- Prove that $\mathbb E_{S,S'\sim D^m}\sup_{h\in H}|L_{S'}(h)-L_S(h)|\le(4+\sqrt{\log\tau_H(2m)})/\sqrt{2m}$ (Shalev-Shwartz and Ben-David, 2014, §6.5.2, proof of Theorem 6.11, pp. 76–77).

## Depends on

- [Uniform convergence property and eps-representative samples](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 6.8 (quantitative fundamental theorem: the uniform-convergence, agnostic and realizable sample complexities), whose upper bounds are proved in Chapter 28; Section 28.1 proves a bound with an extra logarithmic factor and notes that the sharp rate needs chaining. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
