# Stability of the monomorphic states under differential viability selection in the two sexes

Consider one autosomal locus with alleles $A_1$ and $A_2$ in a population with separate sexes, discrete
generations, normal Mendelian segregation and random mating among the selected adults. Let $p_m$ and $p_f$ be
the frequencies of $A_1$ in the male and female mating pools, and $q_m = 1 - p_m$, $q_f = 1 - p_f$. A zygote
receives one gamete from each pool, [independently](bind-map-prod-mk-apply.md), so that in both sexes the
genotypes $A_1A_1$, $A_1A_2$ and $A_2A_2$ have frequencies $p_mp_f$, $p_mq_f + p_fq_m$ and $q_mq_f$ before
selection. In males these three genotypes survive with viabilities $w_{m1}, w_{m2}, w_{m3} > 0$, in females with
viabilities $w_{f1}, w_{f2}, w_{f3} > 0$ (assumed here; the source does not state it), and the survivors form
the next mating pools, in which the frequencies of $A_1$ are

$$p_m' = \frac{2w_{m1}p_mp_f + w_{m2}(p_mq_f + p_fq_m)}{2\bar w_m}, \qquad p_f' = \frac{2w_{f1}p_mp_f + w_{f2}(p_mq_f + p_fq_m)}{2\bar w_f},$$

where $\bar w_s = w_{s1}p_mp_f + w_{s2}(p_mq_f + p_fq_m) + w_{s3}q_mq_f$ for $s \in \{m, f\}$. The map
$T(p_f, p_m) = (p_f', p_m')$ sends the square $[0, 1]^2$ into itself and fixes the two monomorphic states
$(0, 0)$, where $A_1$ is absent, and $(1, 1)$, where $A_2$ is absent. Put

$$\lambda_0 = \frac{w_{f2}}{2w_{f3}} + \frac{w_{m2}}{2w_{m3}}, \qquad \lambda_1 = \frac{w_{f2}}{2w_{f1}} + \frac{w_{m2}}{2w_{m1}}.$$

The Jacobian matrix of $T$ at $(0, 0)$, in the coordinates $(p_f, p_m)$, is

$$J_0 = \begin{pmatrix} w_{f2}/(2w_{f3}) & w_{f2}/(2w_{f3}) \\ w_{m2}/(2w_{m3}) & w_{m2}/(2w_{m3}) \end{pmatrix},$$

whose dominant eigenvalue is $\lambda_0$, and the dominant eigenvalue of the Jacobian matrix of $T$ at $(1, 1)$ is
$\lambda_1$. Call a fixed point $z$ of $T$ locally asymptotically stable if for every $\varepsilon > 0$ there is
$\delta > 0$ such that, for every $x \in [0, 1]^2$ at Euclidean distance $|x - z| < \delta$ from $z$, the iterates
$T^n(x)$ stay within $\varepsilon$ of $z$ for all $n \ge 0$ and converge to $z$, and unstable if there is
$\varepsilon > 0$ such that for every $\delta > 0$ some $x \in [0, 1]^2$ with $|x - z| < \delta$ has an iterate
farther than $\varepsilon$ from $z$. Then:

- $(0, 0)$ is locally asymptotically stable if $\lambda_0 < 1$, and unstable if $\lambda_0 > 1$;
- $(1, 1)$ is locally asymptotically stable if $\lambda_1 < 1$, and unstable if $\lambda_1 > 1$.

## Proof sketch

Derived here; the source computes the Jacobian matrix at $(0, 0)$ and the dominant eigenvalues (p. 177) and
reads stability from them (p. 178).

The numerator of $p_s'$ lies between $0$ and $2\bar w_s$, since
$2\bar w_s - (2w_{s1}p_mp_f + w_{s2}(p_mq_f + p_fq_m)) = w_{s2}(p_mq_f + p_fq_m) + 2w_{s3}q_mq_f \ge 0$, and
$\bar w_s > 0$, since the viabilities are positive and the three genotype frequencies are nonnegative and sum to
$1$; so $T$ maps the square into itself. Substituting $p_m = p_f = 0$ or $p_m = p_f = 1$ shows that both
monomorphic states are fixed.

Near $(0, 0)$ the denominator $\bar w_s$ is close to $w_{s3} > 0$, so $T$ is smooth there, and
$p_s' = \frac{w_{s2}}{2w_{s3}}(p_f + p_m) + O(p_f^2 + p_m^2)$, which gives $J_0$. Its two rows are multiples of
$(1, 1)$, so it has rank at most one, its eigenvalues are $0$ and its trace $\lambda_0$, and
$(1, 1)J_0 = \lambda_0(1, 1)$. Write $L(x) = p_f + p_m$ for $x = (p_f, p_m) \in [0, 1]^2$; on the square,
$L(x) = |p_f| + |p_m|$ is the $\ell^1$ distance of $x$ from $(0, 0)$. The expansion gives
$L(T(x)) = \lambda_0L(x) + O(L(x)^2)$, so for every $\eta > 0$ there is $\delta > 0$ such that
$(\lambda_0 - \eta)L(x) \le L(T(x)) \le (\lambda_0 + \eta)L(x)$ whenever $x \in [0, 1]^2$ and $L(x) < \delta$. If
$\lambda_0 < 1$, choose $\eta$ with $\lambda_0 + \eta < 1$: then $L(T^n(x)) \le (\lambda_0 + \eta)^nL(x)$, so the
orbit of every such $x$ stays in the set $\{L < \delta\}$ and converges to $(0, 0)$. If $\lambda_0 > 1$, choose
$\eta$ with $\lambda_0 - \eta > 1$: then $L$ grows by the factor $\lambda_0 - \eta$ at each step while the orbit
remains in $\{L < \delta\}$, so the orbit of every $x \ne (0, 0)$ in the square leaves that set. The state
$(1, 1)$ is treated in the same way in the coordinates $(q_f, q_m)$, in which $T$ has the same form with the
indices $1$ and $3$ exchanged; this gives the Jacobian matrix at $(1, 1)$, its dominant eigenvalue $\lambda_1$ and
the second item.

## Remarks

In the notation of Kidwell, Clegg, Stewart and Prout, which they take from Owen (1953), $a_s = 2w_{s1}/w_{s2} - 1$
and $b_s = 2w_{s3}/w_{s2} - 1$, so that $\lambda_0 = 1/(b_f + 1) + 1/(b_m + 1)$, their (4a), and
$\lambda_1 = 1/(a_f + 1) + 1/(a_m + 1)$, their (4b); $\lambda_0 < 1$ exactly when $b_fb_m > 1$, and $\lambda_1 < 1$
exactly when $a_fa_m > 1$ (p. 178). They renormalize the viabilities of each sex, to $w_{f1} = w_{m1} = 1$ on
p. 181 and to $w_{f2} = w_{m2} = 1$ on p. 182. When $\lambda_0 = 1$ or $\lambda_1 = 1$ the statement decides
nothing about the corresponding state.

The statement says nothing about interior equilibria. Kidwell, Clegg, Stewart and Prout show that the equilibrium
equations reduce to a cubic, so that there are at most three polymorphic equilibria (p. 173), and that a
monomorphic state changes its stability where a polymorphic equilibrium comes to coincide with it (p. 178). In
their model with overdominance in females and directional selection in males, where the state with $A_1$ absent
is always unstable, they conclude that the polymorphism is maintained if and only if the other monomorphic state
is unstable (p. 181).

## Expansion

The source does not define "stable" and "unstable"; the statement's definitions are the page's reading, on the
square. The following are derived here, not stated in the source.

- Positivity of the viabilities keeps $\bar w_m$, $\bar w_f$ and the denominators of $\lambda_0$ and $\lambda_1$
  positive.
- Numerator and denominator of $p_s'$ are linear in $(w_{s1}, w_{s2}, w_{s3})$, so $T$, $\lambda_0$ and
  $\lambda_1$ do not change when the three viabilities of one sex are multiplied by the same positive number.
- The eigenvalues of $J_0$ are $0$ and $\lambda_0$. The Jacobian matrix of $T$ at $(1, 1)$ is $J_0$ with
  $w_{f3}$ and $w_{m3}$ replaced by $w_{f1}$ and $w_{m1}$, and its eigenvalues are $0$ and $\lambda_1$.
- In the unstable case the proof sketch shows more: every orbit that starts in the square near the state, other
  than the state itself, leaves a fixed neighborhood of it.
- Instability of both monomorphic states does not by itself give a unique or globally attracting interior
  equilibrium.

Statement prerequisites:

- [Random union of a female and a male gamete](bind-map-prod-mk-apply.md)

## Sources

- J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria for models of differential selection in the two sexes under random mating", *Genetics* 85 (1977), 171–183, <https://doi.org/10.1093/genetics/85.1.171>: pp. 172–173, "The model" (assumptions, genotype frequencies before and after selection, the recursions (1a) and (1b), where (1a) is "the frequency of the allele $A_1$ in males after selection, i.e., in the mating pool for the following generation", and the cubic for the polymorphic equilibria); p. 177, the graphs of the equilibrium equations "always pass through the trivial equilibria at (0,0) and (1,1)", Owen's parameters $a_s$, $b_s$, the Jacobian matrix at $(0, 0)$ and the dominant eigenvalues (4a) and (4b), written above as $J_0$, $\lambda_0$ and $\lambda_1$ with the viabilities (substituting their $a_s$ and $b_s$); p. 178, the stability of the monomorphic states; pp. 181–182, the renormalizations and the model with overdominance in females. Read in the scanned published version at Europe PMC (PMC1213615).
