# Reward moment of a reward–transition kernel

Let $\mathsf{p}$ be a reward–transition
kernel with states $\mathcal{X}$ and actions $\mathcal{A}$, and let $q$ be a real number. The
reward moment of order $q$ is

$$M_q = \sup_{(x, a) \in \mathcal{X} \times \mathcal{A}}
  \Bigl( \int_{\mathbb{R} \times \mathcal{X}} |r|^q \, \mathsf{p}(dr, dx' \mid x, a)
  \Bigr)^{1/q} \in [0, \infty],$$

where the powers $|r|^q$ and $(\cdot)^{1/q}$ and the integral of the nonnegative function
$|r|^q$ are taken in $[0, \infty]$, with $1/0 = 0$, and the supremum is $0$ when there is no
pair. The moment conditions take $1 \le q < \infty$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Sections 3.2 and 3.3, take the reward in a space of distributions with bounded moments; neither cited source defines $M_q$.
