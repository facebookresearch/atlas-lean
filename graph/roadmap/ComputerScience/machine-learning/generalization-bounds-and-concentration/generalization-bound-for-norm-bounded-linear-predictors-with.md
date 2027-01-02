# Generalization bound for norm-bounded linear predictors with Lipschitz loss

Let $B,R\ge 0$, let $\mathcal{H} = \{w\in\mathbb R^d : \|w\|_2 \le B\}$ with $d$ finite, and let $\mathcal{D}$ be a distribution on examples $(x,y)\in\mathbb R^d\times\mathcal Y$. Restrict the example space to the measurable set $\{(x,y):\|x\|_2\le R\}$ of full $\mathcal D$-measure.
Let the loss have the form $\ell(w,(x,y)) = \phi(\langle w,x\rangle, y)$ for a function $\phi : \mathbb{R} \times \mathcal{Y} \to \mathbb{R}$, where $a \mapsto \phi(a,y)$ is $\rho$-Lipschitz for every
$y$ and $|\phi(a,y)| \le c$ for all $a \in [-BR, BR]$ and every $y$. Assume that for each fixed $w\in\mathcal H$ the loss is measurable in the example. Then for every $\delta \in (0,1)$, with probability at least
$1-\delta$ over a sample $S$ of $m \ge 1$ independent examples from $\mathcal{D}$, for all $w \in \mathcal{H}$,

$$L_\mathcal{D}(w) \le L_S(w) + \frac{2\rho B R}{\sqrt{m}} + c\sqrt{\frac{2\ln(2/\delta)}{m}}.$$


## Expansion

- Prove the uniform convergence bound for losses bounded by $c$: if $|\ell(h,z)|\le c$ on this restricted example space for every $h$ in a fixed countable dense subset of $\mathcal H$, then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S$, every $h$ in that subset satisfies $L_\mathcal{D}(h)-L_S(h)\le 2\,\mathbb E_{S'\sim\mathcal D^m}\,\mathcal R(\ell\circ\mathcal H\circ S')+c\sqrt{2\ln(2/\delta)/m}$ (Shalev-Shwartz and Ben-David, 2014, Section 26.1, Theorem 26.5, p. 378).
- Prove measurability of the uniform event and of the Rademacher suprema by taking the countable dense subset first. The Lipschitz bound in the score and $\|x\|_2\le R$ give continuity in $w$ of the losses and of both risks, so the same inequality holds throughout the ball (not covered in Shalev-Shwartz and Ben-David, 2014, Section 26.1, Theorem 26.5, p. 378).
- Prove that $|\langle w,x\rangle|\le BR$ whenever $\|w\|_2\le B$ and $\|x\|_2\le R$ (used without proof in Shalev-Shwartz and Ben-David, 2014, Section 26.3, proof of Theorem 26.12, p. 384).
- Prove that under these bounds $|\ell(w,(x,y))|\le c$ for every example in the restricted space (used without proof in Shalev-Shwartz and Ben-David, 2014, Section 26.3, proof of Theorem 26.12, p. 384).
- Prove that, with $F=\{(x,y)\mapsto\phi(\langle w,x\rangle,y):w\in\mathcal H\}$, the Rademacher complexity satisfies $\mathcal R(F\circ S)\le\rho BR/\sqrt m$ with probability $1$ (Shalev-Shwartz and Ben-David, 2014, Section 26.3, proof of Theorem 26.12, p. 384).

## Proof depends on

- [The contraction lemma](rademacher-complexity/rademacher-complexity-coord-map-le.md)
- [Rademacher average of a ball of linear predictors](rademacher-average-linear-ball-le.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 26.12. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
