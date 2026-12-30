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

whose dominant eigenvalue is $\lambda_0$. At $(1, 1)$ the Jacobian has the same form with $w_{f3}$ and $w_{m3}$
replaced by $w_{f1}$ and $w_{m1}$, and its dominant eigenvalue is $\lambda_1$. In both cases the other eigenvalue
is zero. The stability conventions below are those of this page. Call a fixed point $z$ of $T$ locally
asymptotically stable if for every $\varepsilon > 0$ there is
$\delta > 0$ such that, for every $x \in [0, 1]^2$ at Euclidean distance $|x - z| < \delta$ from $z$, the iterates
$T^n(x)$ stay within $\varepsilon$ of $z$ for all $n \ge 0$ and converge to $z$, and unstable if there is
$\varepsilon > 0$ such that for every $\delta > 0$ some $x \in [0, 1]^2$ with $|x - z| < \delta$ has an iterate
farther than $\varepsilon$ from $z$. Then:

- $(0, 0)$ is locally asymptotically stable if $\lambda_0 < 1$, and unstable if $\lambda_0 > 1$;
- $(1, 1)$ is locally asymptotically stable if $\lambda_1 < 1$, and unstable if $\lambda_1 > 1$.

When $\lambda_0 = 1$ or $\lambda_1 = 1$ the statement decides nothing about the corresponding state.

## Remarks

The source's claims beyond the statement above.

In the notation of Kidwell, Clegg, Stewart and Prout, which they take from Owen (1953), $a_s = 2w_{s1}/w_{s2} - 1$
and $b_s = 2w_{s3}/w_{s2} - 1$, so that $\lambda_0 = 1/(b_f + 1) + 1/(b_m + 1)$, their (4a), and
$\lambda_1 = 1/(a_f + 1) + 1/(a_m + 1)$, their (4b); $\lambda_0 < 1$ exactly when $b_fb_m > 1$, and $\lambda_1 < 1$
exactly when $a_fa_m > 1$ (p. 178). They renormalize the viabilities of each sex, to $w_{f1} = w_{m1} = 1$ on
p. 181 and to $w_{f2} = w_{m2} = 1$ on p. 182.

Kidwell, Clegg, Stewart and Prout show that the equilibrium
equations reduce to a cubic, so that there are at most three polymorphic equilibria (p. 173), and that a
monomorphic state changes its stability where a polymorphic equilibrium comes to coincide with it (p. 178). In
their model with overdominance in females and directional selection in males, where the state with $A_1$ absent
is always unstable, they conclude that the polymorphism is maintained if and only if the other monomorphic state
is unstable (p. 181).

## Sources

- J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria for models of differential selection in the two sexes under random mating", *Genetics* 85 (1977), 171–183, <https://doi.org/10.1093/genetics/85.1.171>: pp. 172–173, "The model" (assumptions, genotype frequencies before and after selection, the recursions (1a) and (1b), where (1a) is "the frequency of the allele $A_1$ in males after selection, i.e., in the mating pool for the following generation", and the cubic for the polymorphic equilibria); p. 177, the graphs of the equilibrium equations "always pass through the trivial equilibria at (0,0) and (1,1)", Owen's parameters $a_s$, $b_s$, the Jacobian matrix at $(0, 0)$ and the dominant eigenvalues (4a) and (4b), written above as $J_0$, $\lambda_0$ and $\lambda_1$ with the viabilities (substituting their $a_s$ and $b_s$); p. 178, the stability of the monomorphic states; pp. 181–182, the renormalizations and the model with overdominance in females. Read in the scanned published version at Europe PMC (PMC1213615).
- The Jacobian at $(1, 1)$, the zero eigenvalue at both corners, and the stability conclusions under these
  Euclidean conventions are derived here and proved in `monomorphic_stability`.
