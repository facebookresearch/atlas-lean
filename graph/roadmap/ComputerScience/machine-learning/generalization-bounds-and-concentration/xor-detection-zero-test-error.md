# Zero test error for the XOR detector trained on one example per class

Brutzkus and Globerson give a finite-sample guarantee for XOR detection in which gradient descent trains the convolutional filters and leaves the output weights fixed.

Let $D$ be an [XOR detection distribution](xor-detection-data.md) with input marginal $D_X$, $d\ge4$ patches, target $f^*$ and class-conditional diversity probabilities $p_+$ and $p_-$. Draw **one input from each class** independently, without conditioning on diversity. Train the [max-pooling network](xor-detection-network.md) by the [two-example gradient method](xor-detection-training.md) with $k\ge120$ filters per bank, positive margin $\gamma\ge8$, step size $c_\eta/k$ for $0<c_\eta\le 1/410$ and Gaussian initialization with standard deviation $0<\sigma_g\le c_\eta/(16k^{3/2})$.

Let $c$ denote the numerical constant of §6, $c\le 10^{-10}$. Take an integer training budget $T$ as in Theorem 6.3 and a failure probability $0<\delta<1$ such that

$$
T\ge\frac{28(\gamma+1+8c_\eta)}{c_\eta},\qquad
\delta\ge 1-p_+p_-(1-c-16e^{-8}).
$$

Then with probability at least $1-\delta$ over the training pair and initialization, the filter matrix $W_T$ at step $T$ is a global minimizer of the training loss and its classifier has zero [true error](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/true-error.md):

$$
\Pr_{x\sim D_X}\left[\operatorname{sign}(N_{W_T}(x))\ne f^*(x)\right]=0.
$$

## Depends on

- [XOR detection data and diversity](xor-detection-data.md)
- [Max-pooling network for XOR detection](xor-detection-network.md)
- [Training the XOR detector on one example per class](xor-detection-training.md)
- [True error against a target labelling](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/true-error.md)

## Proof depends on

- [Exact recovery and filter alignment from a diverse XOR pair](xor-detection-diverse-recovery.md)

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §4, §§6–6.1 (parameters and Theorem 6.3), §6.3 (large-network part of Theorem 6.5 and footnote 8); [supplement](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b-supp.pdf), §G, first two sentences (zero test error with two samples).
