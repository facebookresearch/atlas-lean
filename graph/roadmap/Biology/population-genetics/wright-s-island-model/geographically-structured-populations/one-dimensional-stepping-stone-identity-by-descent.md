# Identity by descent in the one-dimensional stepping-stone model

Let $N \ge 1$ be an integer, $0 < \mu \le 1$ and $0 < \nu \le 1$, and let

$$\lambda_2 = \Bigl(2 + \frac{2\mu}{\nu} - \sqrt{\frac{8\mu}{\nu} + \frac{4\mu^2}{\nu^2}}\Bigr)\Big/2,$$

the smaller root of $0 = 1 - \bigl(2 + \frac{2\mu}{\nu}\bigr)\lambda + \lambda^2$. Suppose that
$\phi \colon \mathbb Z \to \mathbb R$ is bounded, satisfies $\phi(-x) = \phi(x)$ for every $x$, and satisfies the
one-generation equations of the symmetric nearest-neighbour stepping-stone model on $\mathbb Z$ in which two events
affecting the two individuals in one generation are ignored:

$$\phi(x) = \nu\phi(x - 1) + (1 - 2\mu - 2\nu)\phi(x) + \nu\phi(x + 1) \qquad (x \ne 0),$$

$$\Bigl(2\mu + 2\nu + \frac{1}{2N}\Bigr)\phi(0) - 2\nu\phi(1) = \frac{1}{2N}.$$

Then for every $x \in \mathbb Z$

$$\phi(x) = \frac{\lambda_2^{|x|}}{1 + 4N\mu + 4N\nu(1 - \lambda_2)}.$$

## Proof sketch

The sketch follows Durrett (pp. 162–163). Rearranged, the first equation reads
$0 = \phi(x - 1) - (2 + \frac{2\mu}{\nu})\phi(x) + \phi(x + 1)$ for $x \ne 0$; restricted to $x \ge 1$ it is a
second-order difference equation whose general solution is $A\lambda_1^x + B\lambda_2^x$, where
$\lambda_1 > \lambda_2$ are the roots of $0 = 1 - (2 + \frac{2\mu}{\nu})\lambda + \lambda^2$, with
$\lambda_1\lambda_2 = 1$ and $\lambda_1 > 1 > \lambda_2$. Boundedness gives $A = 0$, and the symmetry gives
$\phi(x) = B\lambda_2^{|x|}$ (5.5). Substituting this into the second equation gives
$B = (1/2N)/(2\mu + 2\nu(1 - \lambda_2) + 1/2N)$, which is (5.1).

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>: Chapter 5, the model, p. 161; Section 5.1, Theorem 5.1, with
  (5.1)–(5.3), and its proof, with (5.4)–(5.6), pp. 162–163, the colony of $2N$ individuals, pp. 163 and 166;
  Section 5.2, the assumptions (5.11), p. 167, and Theorem 5.5, with (5.13) and (5.14), p. 167, and its proof, with
  $\sigma^2$ the variance of $q$, pp. 168–169.
