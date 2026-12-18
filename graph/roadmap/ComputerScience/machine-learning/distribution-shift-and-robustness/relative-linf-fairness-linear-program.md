# Linear programming under relative ℓ∞ Lipschitz constraints

Let $(V,d)$ be a finite nonempty metric space and $A$ a finite nonempty outcome set. For any fixed loss $L:V\times A\to\mathbb R$, minimizing expected loss for a uniformly drawn input over $(D_\infty,d)$-Lipschitz classifiers is a linear program with polynomially many variables and constraints in $|V|$ and $|A|$. With $p_{x,a}$ the probability of outcome $a$ at input $x$, minimize $|V|^{-1}\sum_{x\in V}\sum_{a\in A}L(x,a)p_{x,a}$ subject to $p_{x,a}\ge 0$ for all $x\in V$, $a\in A$, and $\sum_{a\in A}p_{x,a}=1$ for every $x\in V$. For every ordered pair $(x,y)\in V\times V$ and every $a\in A$, impose $p_{x,a}\le e^{d(x,y)}p_{y,a}$. Taking both orders supplies both likelihood-ratio bounds, including when an outcome has zero mass.

## Depends on

- [Relative ℓ∞ distance between finite probability laws](relative-linf-distance.md)
- [Lipschitz classifiers for relative ℓ∞ distance](relative-linf-lipschitz-classifier.md)
- [Expected loss of a classifier](../calibration-fairness-and-language-generation/algorithmic-fairness/expected-loss.md)
- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)

## Proof depends on

None.

## Sources

- Cynthia Dwork, Moritz Hardt, Toniann Pitassi, Omer Reingold, and Richard Zemel, Fairness Through Awareness, ITCS (2012), manuscript dated November 29, 2011, §2.1, Figure 1 and Lemma 2.2 with its proof, p. 5. https://www.cs.toronto.edu/~zemel/documents/fairAwareItcs2012.pdf
