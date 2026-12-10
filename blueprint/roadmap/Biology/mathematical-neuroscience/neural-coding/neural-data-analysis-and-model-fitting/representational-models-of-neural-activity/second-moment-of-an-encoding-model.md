# Second moment of an encoding model

An encoding model writes the activity of many measurement channels as weighted combinations of features of the experimental conditions, with a prior on the weights. This page asks which second-moment matrix of activity profiles such a model predicts, and when two feature sets give the same representational model.

Let $U \in \mathbb{R}^{K \times P}$ hold the true activity of $P$ measurement channels in $K$ experimental conditions, so that column $u_{\cdot,j}$ is the activity profile of channel $j$. The second-moment matrix of the activity profiles is $G = \frac{1}{P}\sum_{j=1}^{P} u_{\cdot,j}\, u_{\cdot,j}^{\mathsf T} = U U^{\mathsf T}/P$. An encoding model has a feature matrix $M \in \mathbb{R}^{K \times Q}$, which gives the value of each of $Q$ features in each condition, and a feature-weight matrix $W \in \mathbb{R}^{Q \times P}$, which gives the weight of each feature in each channel. $\Omega \in \mathbb{R}^{Q \times Q}$ is the covariance (second moment) of the prior on the columns of $W$. A representational model is a distribution of activity profiles, characterized by its second moment $G$. For two feature sets, $M_1$ and $M_2$ are their feature matrices and $\Omega_1$ and $\Omega_2$ the covariances of their weight priors.

**Theorem.** If $U = M W$ with a $K \times Q$ feature matrix $M$ and feature weights $W \in \mathbb{R}^{Q \times P}$ whose columns have a zero-mean prior with covariance $\Omega$, then
$$
G = \frac{M W W^{\mathsf T} M^{\mathsf T}}{P} = M \Omega M^{\mathsf T}
$$
(in expectation over the prior). Two feature sets with weight covariances $(M_1, \Omega_1)$ and $(M_2, \Omega_2)$ define the same representational model whenever $M_1 \Omega_1 M_1^{\mathsf T} = M_2 \Omega_2 M_2^{\mathsf T}$.

## Expansion

Ridge (Tikhonov) regularization of an encoding model is equivalent to a Gaussian prior on $W$. Under that prior, the encoding model is a statement about $G$, so encoding analysis compares distributions of activity profiles rather than feature sets as such. Without regularization, it compares only the subspaces spanned by the features.

## Sources

- J. Diedrichsen, N. Kriegeskorte, "Representational models: a common framework for understanding encoding, pattern-component, and representational-similarity analysis", PLoS Computational Biology 13(4) (2017) e1005508, Methods, encoding analysis, Eqs. (7), (12), (14), <https://doi.org/10.1371/journal.pcbi.1005508> (PMC5421820).
