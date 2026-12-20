# Separability with a margin and a radius bound

Let $D$ be a probability distribution on $\mathbb R^d\times\{-1,1\}$, where $d\ge 1$ is an integer. For a margin $\gamma>0$ and a radius bound $\rho\ge 0$, call $D$ **separable with a $(\gamma,\rho)$-margin** if there are a vector $u\in\mathbb R^d$ of Euclidean norm one and a real offset $b$ such that

$$
\Pr_{(x,y)\sim D}\!\left[
  y(\langle u,x\rangle+b)\ge\gamma
  \ \text{and}\ \|x\|_2\le\rho
\right]=1.
$$

For **homogeneous** separation with this margin and radius the witness must have $b=0$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §15.1.2, Definition 15.3, p. 206. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
