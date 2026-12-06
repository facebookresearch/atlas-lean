# Stochastic tunneling limit of the waiting time for $m$ mutations

In the [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md), fix
$m \ge 2$, let the mutation rates $u_1, \dots, u_m > 0$ depend on $N$, and let

$$r_{j,m} = u_{j+1}^{1/2}u_{j+2}^{1/4}\cdots u_m^{1/2^{m-j}} \quad (1 \le j < m), \qquad r_{0,m} = u_1r_{1,m}.$$

Suppose that, as $N \to \infty$:

1. $Nu_1 \to 0$;
2. for $j = 1, \dots, m - 1$ there is a constant $b_j > 0$ with $u_{j+1}/u_j > b_j$ for all $N$;
3. there is an $a > 0$ with $N^au_m \to 0$;
4. $Nr_{1,m} \to \infty$.

Then for every $t > 0$,

$$\lim_{N \to \infty} P\bigl(\tau_m > t/(Nr_{0,m})\bigr) = e^{-t}.$$

## Remarks

This is Theorem 2 of Durrett, Schmidt and Schweinsberg, their (1.2) and (1.3). They explain condition 4,
$1/r_{1,m} \ll N$, as the condition for the branching process approximation of the mutant families to hold, and
as ensuring that a type $m$ individual appears before any type $1$ mutation fixes, which for $m = 2$ Iwasa, Michor
and Nowak called stochastic tunneling; condition 1 makes the waiting time exponential, since otherwise the time
between the type $1$ mutation that will have a type $m$ descendant and the birth of that descendant is not
negligible; conditions 2 and 3 are technical, and when all $u_j$ equal $\mu$, condition 2 holds trivially,
$r_{1,m} = \mu^{1 - 2^{-(m-1)}}$, and conditions 1 and 4 become $N^{-1/(1 - 2^{-(m-1)})} \ll \mu \ll N^{-1}$, which
imply condition 3 (Section 1). Their Theorem 3 treats the borderline case
$(Nr_{1,m})^2 \to \gamma > 0$, in which $u_1\tau_m$ converges to an exponential law with a rate $\alpha > 1$, and
Schweinsberg's Theorem 2, part 3, is the case of equal rates.

## Proof sketch

Durrett, Schmidt and Schweinsberg's proof (Sections 4 and 5). Let $q_m$ be the probability that a single type $1$
individual, in a population otherwise of type $0$ with no further type $1$ mutations, eventually has a type $m$
descendant. Under conditions 2, 3 and 4, $q_m \sim r_{1,m}$ (Proposition 4.1), by comparison with a multitype
branching process in which individuals die and give birth at rate $1$ and type $j$ individuals mutate to type
$j + 1$ at rate $u_{j+1}$, whose corresponding probabilities are asymptotic to $r_{j,m}$ (Lemma 4.1). Type $1$
mutations occur at rate about $Nu_1$, so those that will have a type $m$ descendant occur at rate about
$Nu_1r_{1,m} = Nr_{0,m}$; a Poisson approximation for the number of such mutations by time $t/(Nr_{0,m})$, from
Theorem 1 of Arratia, Goldstein and Gordon (Lemma 5.1), with a second moment bound for two mutant families
(Lemma 5.2) and condition 1 to make the delay before the type $m$ birth negligible, gives the exponential limit.

## Expansion

The following are derived here, not stated in the sources.

- For $m = 2$, $r_{1,2} = u_2^{1/2}$ and $r_{0,2} = u_1u_2^{1/2}$, so the conclusion is the case $\lambda = 0$ of the
  [stochastic tunneling limit for two mutations](stochastic-tunneling-limit-of-the-waiting-time-for-two-mutations.md),
  which needs neither condition 2 nor condition 3 and only $u_2 \to 0$ beside conditions 1 and 4.
- For $m = 3$, $r_{1,3} = u_2^{1/2}u_3^{1/4}$, and with $u_1 = u_2 = u_3 = \mu$ the time scale is
  $1/(N\mu^{7/4})$ and the range is $N^{-4/3} \ll \mu \ll N^{-1}$.

## Depends on

- [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md)

## Proof depends on

- [Probability of no occurrence](../../../../Probability/central-limit-theorems/chen-stein-poisson-approximation/abs-prob-w-eq-zero-sub-exp-le.md)

## Sources

- R. Durrett, D. Schmidt and J. Schweinsberg, "A waiting time problem arising from the study of multi-stage
  carcinogenesis", *Ann. Appl. Probab.* 19 (2009), 676–718, <https://doi.org/10.1214/08-AAP559>, Section 1, (1.2),
  Theorem 2 and (1.3), the discussion of its conditions, and Theorem 3; Section 4, Proposition 4.1 and Lemma 4.1;
  Section 5, Lemmas 5.1 and 5.2; read in the electronic reprint of the published article, arXiv:0707.2057v3,
  which differs from it only in pagination and typographic detail.
- J. Schweinsberg, "The waiting time for $m$ mutations", *Electron. J. Probab.* 13 (2008), paper no. 52,
  1442–1478, <https://doi.org/10.1214/EJP.v13-540>, Section 2.1, Theorem 2, part 3, and the remark after it,
  p. 1446 (the case of equal mutation rates).
