# Holomorphic germs from moduli on a discrete spiral

Fix $0<\rho<1$ and $\theta\in\mathbb R$. At the labeled points $z_n=\rho^n e^{in\theta}$ observe the real numbers $y_n=\log|f(z_n)|$ for all sufficiently large integers $n$. Here $f$ is a holomorphic germ at zero, not identically zero. Write its local expansion uniquely as

$$ f(z)=a z^m\exp\!\left(\sum_{k\ge1}c_k z^k\right),\qquad a\ne0,\quad m\in\mathbb Z_{\ge0}.$$

The exponent has zero constant term. The $c_k$ are coefficients of the **normalized logarithm**, not of $f$. Exact readings recover $m$ and $|a|$. If $\theta/\pi$ is irrational, they recover every $c_k$, hence $f$ up to one constant phase. If $\theta/\pi=p/q$ in lowest terms, $q>0$, they recover $c_k$ for $q\nmid k$ and $\operatorname{Re}c_k$ for $q\mid k$. Two germs give identical readings on a tail exactly when, in the rational case,

$$ g(z)=\eta f(z)\exp(iH(z^q)),\qquad |\eta|=1,$$

where $H$ is a convergent power series at zero with real coefficients and $H(0)=0$. This includes a single ray and an alternating pair of opposite rays ($q=1$).

**Errors at the scale of one coefficient.** Suppose $\theta/\pi$ is irrational, $N\ge1$ and $\varepsilon\ge0$. Let the observed real sequence now satisfy

$$\limsup_{n\to\infty}\rho^{-Nn}\,|y_n-\log|f(z_n)||\le\varepsilon.$$

The order, leading modulus and every $c_k$ with $k<N$ are still determined exactly. For any admissible record compute these quantities, put

$$ b_n=\rho^{-Nn}\left[y_n-mn\log\rho-\log|a|-\sum_{k=1}^{N-1}\rho^{kn}\operatorname{Re}(c_ke^{ikn\theta})\right],$$

and form the closed set

$$ S(y)=\{c\in\mathbb C:\limsup_n|b_n-\operatorname{Re}(c e^{iNn\theta})|\le\varepsilon\}.$$

This is the exact set of feasible $c_N$. For absolute complex error, the least worst-case error over all rules using the entire tail is

$$\inf_{A}\ \sup_{f,y\ \mathrm{admissible}} |A(y)-c_N(f)|=\frac{2\varepsilon}{\sqrt3}.$$

A center of the smallest enclosing disc of $S(y)$ gives an optimal rule. For $\varepsilon>0$ three explicit entire zero-free functions admit the same data and attain the lower bound. The error model is for **log-modulus** and its limit superior; this is not a finite-sample claim or an assertion for fixed additive noise in the modulus.

## Depends on

- [Analytic Rep](../../several-complex-variables/rings-of-convergent-power-series/analytic-rep.md): two representatives define the same germ if they agree on some neighborhood of zero. Each spiral tail lies in every such neighborhood eventually. A nonzero germ can have a zero at the origin but has no other zeros sufficiently near it; thus the tail readings are finite regardless of what happens to earlier points.
- [Taylor Coeff](../../several-complex-variables/rings-of-convergent-power-series/taylor-coeff.md): in one variable we use the ordinary Taylor coefficients, with the factorial absorbed into the coefficient. The leading coefficient $a$ is that of the first nonzero monomial of $f$, and the choice of its phase does not alter the normalized logarithm.

## Proof depends on

- [The Taylor series of a holomorphic map converges to it](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md): on a sufficiently small disc the Taylor series gives $f(z)=a z^m u(z)$ where $u(0)=1$. Shrink the disc until $|u-1|<1/2$. The series for $\log(1+(u-1))$ gives a holomorphic logarithm $h$ with $h(0)=0$; any two such logarithms differ by a constant in $2\pi i\mathbb Z$, hence coincide. Conversely the displayed expansion defines a germ for any $m,a$ as above and convergent $h$. Evaluating on the spiral gives the radial logarithmic term $mn\log\rho$, the constant $\log|a|$, and the regular harmonic modes $\rho^{kn}\operatorname{Re}(c_k e^{ikn\theta})$. For every fixed $k$, deleting all powers up to $k$ from $h$ leaves $z^{k+1}$ times a bounded function on a smaller closed disc; at the sample points its real part is $O_{f,k}(\rho^{(k+1)n})$. No convergence radius common to all candidate functions is required. Consequently $m=\lim_n y_n/(n\log\rho)$ and $\log|a|=\lim_n(y_n-mn\log\rho)$, both for exact readings and under the stated vanishing-noise bound.
- [Local normal form](exists-eq-add-pow-of-analytic-order-at-e.md): after removing the vanishing monomial, it is the normalized analytic unit whose coefficients have to be distinguished. To do so, successively subtract the known real contributions below degree $k$, as well as the order and constant terms, and divide by $\rho^{kn}$; call the residual $b_{k,n}$. For exact readings it equals $\operatorname{Re}(c_k e^{ikn\theta})+o(1)$. Under the noise bound it still has this form whenever $k<N$, because the scaled error is then $O(\rho^{(N-k)n})$. Start at $k=1$ with the lower sum empty. If $e^{2ik\theta}\ne1$, recover $c_k$ by twice the Cesàro mean of $b_{k,n}e^{-ikn\theta}$. Indeed twice the corresponding noiseless leading summand is $c_k+\bar c_k e^{-2ikn\theta}$, the oscillatory average tends to zero by the finite geometric sum, and an $o(1)$ term has zero Cesàro mean. Any fixed finite prefix can be omitted. If $e^{2ik\theta}=1$, the multiplier $e^{ikn\theta}$ is real with modulus one; $b_{k,n}e^{-ikn\theta}\to\operatorname{Re}c_k$. The invisible imaginary part never contributes to any subtraction on these samples, so the induction works in all higher degrees. This proves exact recovery of all claimed components, including every lower logarithmic coefficient in the irrational noisy case.

In the rational case the resonance occurs precisely at multiples of $q$. Thus for two exact partners the normalized logarithms differ by $i\sum_{j\ge1}d_j z^{qj}$ with $d_j$ real. This gives a convergent power series $H(w)=\sum_{j\ge1}d_j w^j$: absolute convergence of the difference at a small radius $r>0$ implies absolute convergence of $H$ at $r^q$. Their leading coefficients have the same modulus. Conversely $z_n^q=\rho^{qn}(-1)^{pn}$ is real, so $\exp(iH(z_n^q))$ has modulus one eventually. These are all and only the stated ambiguities. For irrational $\theta/\pi$ there is no resonance at a positive degree, so equality of all normalized Taylor coefficients gives equality of germs up to phase.
- [Weyl's equidistribution criterion](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md): for the noisy coefficient at $N$, the higher-order tail in the normalized residual is $o(1)$. Hence every compatible germ supplies a coefficient in $S(y)$. Conversely for $c\in S(y)$ take the entire function $|a|z^m\exp(\sum_{1\le k<N}c_k z^k+c z^N)$, with the previously recovered data. Its log-modulus satisfies the limsup bound by the definition of $S(y)$. Thus no additional analytic constraint reduces this set. Admissibility ensures $b_n$ is bounded on a tail; the function $c\mapsto\limsup_n|b_n-\operatorname{Re}(c e^{iNn\theta})|$ is 1-Lipschitz by the triangle inequality and convex by subadditivity of limit superior for bounded sequences. In particular $S(y)$ is closed and convex.

For $c,d\in S(y)$ one has $\limsup_n|\operatorname{Re}((c-d)e^{iNn\theta})|\le2\varepsilon$. The phases $e^{iNn\theta}$ visit every arc infinitely often: for each nonzero integer $j$ the Cesàro means of $e^{ijNn\theta}$ tend to zero by the geometric-sum identity since $\theta/\pi$ is irrational. Weyl’s criterion gives equidistribution, hence the required tail density. The maximum projection of $c-d$ over all unit directions has absolute value $|c-d|$, and continuity and tail density make that the limit superior. Therefore $S(y)$ has diameter at most $2\varepsilon$ and, being nonempty and closed, is compact.
- [Jung's theorem](../../../../Geometry/euclidean-geometry/spheres/jung.md): identify the coefficient plane with Euclidean $\mathbb R^2$. The least enclosing radius for $S(y)$ is attained because the supremum distance to this compact set is continuous in the center and tends to infinity as the center goes to infinity. It is the exact conditional minimax error, since every member is feasible for the same record. The factor in Jung’s theorem in dimension two is $1/\sqrt3$ times the diameter, giving radius at most $2\varepsilon/\sqrt3$. For $\varepsilon=0$ the nonempty set is a singleton.

For sharpness when $\varepsilon>0$, let $R=2\varepsilon/\sqrt3$ and $c_j=R e^{2\pi i j/3}$ for $j=0,1,2$. Use $f_j(z)=\exp(c_j z^N)$. For each $n$ take the midpoint $d_n$ of the largest and smallest of the three real projections $\operatorname{Re}(c_j e^{iNn\theta})$, and set $y_n=\rho^{Nn}d_n$. All pairwise distances between the $c_j$ are $2\varepsilon$, so every projected range has length at most $2\varepsilon$. This same record satisfies the prescribed bound for each function at every $n$. For any estimate $u$, the mean of the three squared errors is $|u|^2+R^2$, since $\sum c_j=0$. At least one error is therefore at least $R$, matching the upper bound. The worst case comes from three indistinguishable coefficients, not merely an antipodal pair.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.7)–(6.4.10), printed p. 227, for the angular modes and the radial powers regular at the center of a disc. The discrete-spiral recovery, the rational ambiguity classification, the lower-jet and feasible-set results, and the sharp minimax bound are deductions here.
