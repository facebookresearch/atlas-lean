# Rényi entropy rate of order two for a Markov DNA source

Let $(S_k)$ be an [order-one Markov chain](../../motifs-and-regulatory-genomics/pattern-counts-under-markov-sources/is-order-markov-chain.md) on the alphabet $\{1,2,3,4\}$ that is [stationary](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md) and [ergodic](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/is-ergodic.md). Its transition matrix is $Q=[q_{ij}]_{i,j\in\{1,2,3,4\}}$, with the indexing convention

$$
q_{ij}=\Pr(S_k=i\mid S_{k-1}=j).
$$

Define the matrix of squared entries by

$$
\bar Q=[q_{ij}^{2}]_{i,j\in\{1,2,3,4\}},
$$

and write

$$
\rho_{\max}(\bar Q)
=
\max\{|\rho|:\rho\text{ is an eigenvalue of }\bar Q\}
$$

over the [eigenvalues](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $\bar Q$. With $\log$ denoting the natural logarithm, the order-two Rényi entropy rate is

$$
H_2(Q)=\log\left(\frac{1}{\rho_{\max}(\bar Q)}\right).
$$

The Markov DNA model retains the circular sequence and read-sampling setup of the [circular shotgun sampling model](iid-circular-shotgun-sampling-model.md), replacing its i.i.d. DNA source by this Markov source.

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Minimum normalized coverage depth for perfect reconstruction](minimum-normalized-coverage-depth.md)
- [Order-d Markov chain of letters](../../motifs-and-regulatory-genomics/pattern-counts-under-markov-sources/is-order-markov-chain.md)
- [Stationary distribution](../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Ergodic finite Markov chain](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/is-ergodic.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

None.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, “Markov DNA Model,” “Formulation and Result,” order-two Rényi entropy-rate formula. <https://arxiv.org/abs/1203.6233>
