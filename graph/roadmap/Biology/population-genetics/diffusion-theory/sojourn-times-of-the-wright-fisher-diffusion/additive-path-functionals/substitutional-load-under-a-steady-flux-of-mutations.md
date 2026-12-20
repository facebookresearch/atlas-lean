# Substitutional load per generation under a steady flux of advantageous mutations

Let $s > 0$ and $h$ be real numbers, $N_e > 0$, $\nu_m \ge 0$ and $0 < p \le 1$, and let $\phi$, $F$, $u$ and $L$ be the transition density, the [expected total substitutional load](substitutional-load-of-a-gene-substitution.md), the fixation probability and the load for one gene substitution of the diffusion with mean change $sx(1 - x)\bigl(h + (1 - 2h)x\bigr)$ and variance of change $x(1 - x)/(2N_e)$ per generation. Consider a population at equilibrium in which, in each generation, mutant alleles become advantageous at $\nu_m$ loci on average, each at a different locus, with selective advantages $s$ in homozygotes and $sh$ in heterozygotes and initial frequency $p$, so that $\nu_m\phi(p, x; t)\, dx$ is the contribution to the present frequency class $(x, x + dx)$ of the mutants that became advantageous $t$ generations earlier. The substitutional load of the present generation, summed over these contributions with the [substitutional load](substitutional-load-with-dominance.md) $\ell$, is

$$L_e = \int_0^1\int_0^\infty \nu_m\, \phi(p, x; t)\, \ell(x)\, dx\, dt = \nu_m F(p) = K L(p), \qquad K = \nu_m u(p),$$

where $K$ is the average number of gene substitutions per generation. For $\nu_m = 0$ both sides are $0$.

## Remarks

The source's claims beyond the statement above. $L$ is the load for one gene substitution, while $L_e$ is the load in any one generation of a population in which substitutions proceed at the rate $K$, which may be much smaller than $\nu_m$ because each mutant is fixed only with probability $u(p)$. With semidominant mutants, infinitely many loci available and the derivation deferred, the average number of loci per individual made heterozygous by these mutants is $H(p) = 4(\nu_m/s)\bigl(u(p) - p\bigr)$, (5.2). For semidominant mutants with $2N_e s \gg 1$ and $2N_e sp \ll 1$, approximately $u(p) = 2N_e sp$ and $L(p) = 2\bigl(1 + \ln(1/p)\bigr)$; when each mutant is a new allele in a population of $N$ diploid individuals, $p = 1/(2N)$. With $2N = 10^5$, $N_e = N/2$ and $s/2 = 0.01$ this gives $u = 0.01$ and $L = 25.0$, and a substitution every $300$ generations needs $L_e = 0.083$ per generation. For nearly neutral mutants, $2N_e s \ll 1$, approximately $u(p) = p + N_e sp(1 - p)$ and $L(p) = 4N_e s\ln(1/p)$ (Kimura and Maruyama 1969, §5, pp. 112–113).

## Depends on

- [Expected total substitutional load and load for one gene substitution](substitutional-load-of-a-gene-substitution.md)
- [Substitutional load at one locus with dominance](substitutional-load-with-dominance.md)

## Proof depends on

None.

## Sources

- M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity* 24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>: §5, (5.1), (5.2) and the paragraphs before and after them, pp. 111–113.
