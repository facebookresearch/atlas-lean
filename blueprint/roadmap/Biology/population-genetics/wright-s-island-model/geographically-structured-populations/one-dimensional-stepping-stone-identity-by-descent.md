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

## Proof depends on

- [Closed form for linear recurrences with distinct characteristic roots](../../../../Algebra/algebraic-identities/binet-formulas-for-linear-recurrences/exists-unique-eq-sum-pow-of-injective.md)

## Remarks

In Durrett's discrete-time stepping-stone model, in each generation an individual of colony $x$ mutates to a new
type with probability $\mu$ and, with probability $(1 - \mu)p(x, y)$, takes the type of an individual chosen at
random from colony $y$ in the previous generation, independently for all individuals, where $p(x, x) = 1 - \nu$ and
$p(x, x + 1) = p(x, x - 1) = \nu/2$ (p. 161); each colony holds $2N$ individuals (pp. 163 and 166). His Theorem 5.1
states that the probability $\phi(x)$ that two individuals sampled from colonies that differ by $x$ are identical by
descent in equilibrium is the displayed value. His proof obtains the two equations by considering one generation
and supposing that $\mu$ and $\nu$ are small enough that the probability of two events affecting the two individuals
can be ignored, with $\phi(1) = \phi(-1)$ and the probability $1/2N$ that two lineages in one colony coalesce in one
step; it uses the symmetry $\phi(-x) = \phi(x)$ and that $\phi$, a probability, stays bounded (pp. 162–163). The
statement above is that argument with its two equations as hypotheses. The hypotheses $\mu > 0$ and $\nu > 0$ are
added: $\lambda_2$ has $\nu$ in a denominator, and the proof takes the general solution $A\lambda_1^x + B\lambda_2^x$
with two distinct roots and $\lambda_1 > 1 > \lambda_2$ (p. 162), which needs $\mu > 0$. The bounds $\mu \le 1$ and
$\nu \le 1$ are the source's, as $\mu$ and $\nu$ are probabilities (p. 161).

If $\mu \ll \nu$, Durrett gives $\lambda_2 \approx 1 - \sqrt{2\mu/\nu}$,
$\phi(0) \approx 1/(1 + 4N\sqrt{2\mu\nu})$ (5.2) and $\phi(x) \approx \phi(0)(1 - \sqrt{2\mu/\nu})^{|x|}$ (5.3), and
notes that these agree with formulas of Malécot (p. 162). For an irreducible migration kernel on $\mathbb Z$ with
$p(0, 0) = 1 - \nu$ and $p(0, x) = \nu q(x)$, where $q(0) = 0$, $q$ has the symmetries of $\mathbb Z$ and a finite
third moment ((5.11), p. 167), and $\sigma^2$ is the variance of $q$ (p. 168), his Theorem 5.5 gives
$\phi(0) \approx 1/(1 + 4N(2\mu\nu\sigma^2)^{1/2})$ (5.13) and $\phi(x) \approx \phi(0)\exp(-|x|/\ell)$ (5.14) with
$\ell = (\nu\sigma^2/2\mu)^{1/2}$ (p. 167, proof pp. 168–169).

For the correlation of gene frequencies in the same geometry, see the
[equilibrium correlation in the one-dimensional stepping-stone model](one-dimensional-stepping-stone-correlation.md);
for a finite ring of colonies, see
[stationary identity by descent in the circular stepping-stone model](../../allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/circular-stepping-stone-model-exact-stationary-i.md);
for the general formulation by the motion of ancestral lineages, see
[isolation by distance](../../../coalescent-theory/structured-and-spatial-coalescents/structured-coalescent/isolation-by-distance.md).

## Proof sketch

The sketch follows Durrett (pp. 162–163). Rearranged, the first equation reads
$0 = \phi(x - 1) - (2 + \frac{2\mu}{\nu})\phi(x) + \phi(x + 1)$ for $x \ne 0$; restricted to $x \ge 1$ it is a
second-order difference equation whose general solution is $A\lambda_1^x + B\lambda_2^x$, where
$\lambda_1 > \lambda_2$ are the roots of $0 = 1 - (2 + \frac{2\mu}{\nu})\lambda + \lambda^2$, with
$\lambda_1\lambda_2 = 1$ and $\lambda_1 > 1 > \lambda_2$. Boundedness gives $A = 0$, and the symmetry gives
$\phi(x) = B\lambda_2^{|x|}$ (5.5). Substituting this into the second equation gives
$B = (1/2N)/(2\mu + 2\nu(1 - \lambda_2) + 1/2N)$, which is (5.1).

## Expansion

The following are derived here, not stated in the sources.

- Multiplied by $\nu$, the quadratic for $\lambda_2$ reads $\nu\lambda^2 - 2(\nu + \mu)\lambda + \nu = 0$. The ratio
  $\phi(x)/\phi(0) = \lambda_2^{|x|}$ does not involve $N$.
- For $\mu > 0$, $(2 + \frac{2\mu}{\nu})^2 > 4$, so the two roots are real and distinct, and the general solution
  used in the proof sketch is the closed form of the linear recurrence linked above.
- The conclusion extends to $\mu = 0$, which the statement leaves out. There Durrett's ordering
  $\lambda_1 > 1 > \lambda_2$ fails, as $\lambda_1 = \lambda_2 = 1$, but the solutions of the first equation for $x \ge 0$
  are then $A + Bx$, so a bounded even solution is constant on $\mathbb Z$, and the second equation gives
  $(2\nu + \frac{1}{2N})\phi(0) - 2\nu\phi(0) = \frac{1}{2N}$, that is $\phi = 1$, which is the displayed value at
  $\lambda_2 = 1$, $\mu = 0$.
- Numerically, for $(\mu, \nu, N)$ = (0.00001, 0.1, 10), (0.01, 0.5, 3), (0.3, 0.9, 1) and (0.5, 1, 100), the
  displayed $\phi$ satisfies both equations for $|x| < 30$ to within $10^{-15}$.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008),
  <https://doi.org/10.1007/978-0-387-78168-6>: Chapter 5, the model, p. 161; Section 5.1, Theorem 5.1, with
  (5.1)–(5.3), and its proof, with (5.4)–(5.6), pp. 162–163, the colony of $2N$ individuals, pp. 163 and 166;
  Section 5.2, the assumptions (5.11), p. 167, and Theorem 5.5, with (5.13) and (5.14), p. 167, and its proof, with
  $\sigma^2$ the variance of $q$, pp. 168–169.
