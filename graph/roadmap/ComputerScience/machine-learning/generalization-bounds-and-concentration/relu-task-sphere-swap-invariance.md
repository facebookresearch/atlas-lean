# Sphere-swap invariance in the ReLU task

Set $r_{-1}=1$ and $r_{+1}=1.1$. Let $P$ be the law of $(X,Y)$ obtained by drawing a fair sign $Y\in\{-1,1\}$ and then drawing $X$ from normalized surface measure on the sphere $\{x\in\mathbb R^{1000}:\lVert x\rVert_2=r_Y\}$, where $\lVert\cdot\rVert_2$ is the Euclidean norm. For any integer $m\ge 1$, start with an ordered sample $S= ((X_i,Y_i))_{i=1}^m$ of $m$ independent draws from $P$. Replace each entry by $((r_{-Y_i}/r_{Y_i})X_i,-Y_i)$. The transformed sample has the same joint law $P^{\otimes m}$ as $S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vaishnavh Nagarajan and J. Zico Kolter, "Uniform convergence may be unable to explain generalization in deep learning", NeurIPS (2019), arXiv:1902.04742v4, Section 3.2, Setup and the radial construction of the paired sample, pp. 8–9.
