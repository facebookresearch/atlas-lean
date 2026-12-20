# Hard-margin SVM programs

Let $d,m\ge 1$ be integers and let $S=((x_i,y_i))_{i=1}^m$ be a sample in $\mathbb R^d\times\{-1,1\}$. Use the Euclidean inner product and norm. The affine hard-margin support vector machine (SVM) program is

$$
\min_{w\in\mathbb R^d,\ b\in\mathbb R}\|w\|_2^2
\quad\text{subject to}\quad y_i(\langle w,x_i\rangle+b)\ge 1
\quad (1\le i\le m).
$$

The homogeneous program fixes the offset $b$ at zero. A homogeneous hard-margin SVM solution is a vector $w$ minimizing $\|w\|_2^2$ among the vectors satisfying $y_i\langle w,x_i\rangle\ge 1$ for every $i$. Here the solution denotes the minimizing vector itself, without normalization.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §§15.1 and 15.1.1, (15.2) and (15.3), pp. 204–205; §26.3, (26.19), p. 384. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
