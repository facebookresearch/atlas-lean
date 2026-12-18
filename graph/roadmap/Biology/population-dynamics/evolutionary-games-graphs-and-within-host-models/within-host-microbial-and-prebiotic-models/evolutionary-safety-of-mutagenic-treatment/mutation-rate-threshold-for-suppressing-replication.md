# Mutation rate threshold for suppressing replication

In the within-host model of a virus with replication rate $b > 0$, clearance rate $a > 0$,
fidelity $q = 1 - u$ and $m \ge 1$ sites at which any mutation makes the resulting genome nonviable, for positive initial
total virus, the total grows exponentially if $b q^{\,m} > a$ and declines if $b q^{\,m} < a$. A
mutagenic treatment that raises the mutation rate to $u_1 < 1$ therefore makes a positive total
virus decline exactly when $b (1 - u_1)^m < a$, that is when

$$m \log\frac{1}{1 - u_1} \ >\ \log\frac{b}{a}.$$

Since $u_1 \le \log\frac{1}{1 - u_1} \le \frac{u_1}{1 - u_1}$, the condition
$u_1 > \log(b/a)/m$ is sufficient for this, and $\frac{u_1}{1 - u_1} > \log(b/a)/m$ is necessary.

With $0 < a < b$, the untreated model has error threshold
$u_e = 1 - (a/b)^{1/m}$, which lies in $(0, 1)$ and is the unique solution $u_e < 1$ of
$b\,(1 - u_e)^m = a$; for $u < 1$, $b (1 - u)^m < a$ holds exactly when $u > u_e$. The source
takes for $a$ here the clearance rate $a_0$ of the growth phase.

## Depends on

- [Wild-type and mutant dynamics under mutagenesis](wild-type-and-mutant-dynamics-under-mutagenesis.md)

## Proof sketch

The condition is Eigen's error threshold applied to the viable-genome fraction: replication
survives only while the probability $q^m$ that none of the $m$ essential positions mutates exceeds
the clearance-to-birth ratio $a/b$. The two bounds follow from $u \le \log(1/(1-u)) \le u/(1-u)$
for $u < 1$. A drug that clears this threshold is evolutionarily safe for free, because the viral
population cannot expand at all; a weaker drug only reduces virus load, and then the mutant output
has to be compared with the untreated case.

## Sources

- G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven by antiviral
  treatment", PLoS Biology 21 (2023) e3002214, [Methods, Eq. (24)](https://journals.plos.org/plosbiology/article?id=10.1371/journal.pbio.3002214#sec026);
  [the error threshold at the end of the peak-load treatment subsection](https://journals.plos.org/plosbiology/article?id=10.1371/journal.pbio.3002214#sec008),
  <https://doi.org/10.1371/journal.pbio.3002214> (PMC10409280).
