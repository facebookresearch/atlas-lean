# Prime sums of Dirichlet characters near s = 1

As the real number $s$ tends to $1$ from above, with $p$ running over the primes,

$$\sum_p p^{-s} = \log\bigl(1/(s-1)\bigr) + O(1),$$

and for every Dirichlet character $\chi$ mod $M$, $M \ge 1$, other than the principal character mod $M$, extended by
$\chi(p) = 0$ for $p \mid M$,

$$\sum_p \chi(p)\, p^{-s} = O(1).$$

Deligne and Serre use these two estimates in §8.7 to show that the representation of a weight-one cusp form is
[irreducible](irreducibility-of-the-galois-representation-of-a-weight-one-cusp-form.md), citing Serre's *Cours
d'arithmétique*. Both come from the logarithm of an Euler product: for $\operatorname{Re}(s) > 1$,
$\log L(s, \chi) = \sum_p \chi(p) p^{-s} + \sum_p \sum_{m \ge 2} \chi(p)^m p^{-ms}/m$, and the double sum stays bounded as
$s \to 1$. The first estimate then follows from the simple pole of $\zeta(s)$ at $s = 1$, the second from the holomorphy of
$L(s, \chi)$ at $s = 1$ and $L(1, \chi) \neq 0$. A Dirichlet character $\chi$ mod $M$ is a Hecke character of $\mathbb{Q}$ of finite order through the
primitive character that induces it, so that $L(s, \chi)$ is the Hecke $L$-function of that character up to the Euler
factors at the primes dividing $M$, which are holomorphic and nonzero near $s = 1$.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Dirichlet density of primes in an arithmetic progression](../../../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md), whose proof gives, for $a$ prime to $M$, $\sum_{p \equiv a \bmod M} p^{-s} = \varphi(M)^{-1} \log\bigl(1/(s-1)\bigr) + O(1)$ as $s \to 1^+$: the case $a = M = 1$ is the first estimate, and summing $\chi(a)$ times these over the residues $a$ prime to $M$, with $\sum_a \chi(a) = 0$, gives the second

## Informally uses

- [Meromorphic continuation of Hecke L-functions](../../../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md), for the simple pole of $\zeta$ at $s = 1$ and the holomorphy of $L(s, \chi)$ there, in the proof through the Euler product
- [Non-vanishing of Hecke L-functions on the line Re s = 1](../../../../../zeta-l-functions/dirichlet-l-functions/hecke-l-function-nonvanishing-on-re-one.md), for $L(1, \chi) \neq 0$, in the same proof

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, p. 526 ("Lorsque s tend vers 1, on a
  $\sum p^{-s} = \log(1/(s-1)) + \mathrm{O}(1)$"; "il en résulte (cf. par exemple [21], VI.4.2) que
  $\sum \chi_1(p)\overline{\chi}_2(p)p^{-s} = \mathrm{O}(1)$").
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  chap. V, §2, Theorem 2.1, p. 154 (the pole of $\zeta$ and $L(1, \chi) \neq 0$ for $\chi \neq \chi_0$), and the text after it,
  pp. 154–155 ($\sum 1/p^s \sim \log \frac{1}{1-s}$; for $\chi \neq \chi_0$, $f_\chi(s) = \sum_{p \nmid m} \chi(p)/p^s$ "is bounded near
  s = 1").
- J.-P. Serre, *Cours d'arithmétique*, Presses Universitaires de France, Paris (1970), VI.4.2, as cited in Deligne–Serre
  (1974), p. 526, and chap. VI, Propositions 10 and 12 and Théorème 1, as cited in Milne, p. 154; not read.
