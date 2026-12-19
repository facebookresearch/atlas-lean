# Equilibrium of meiotic drive with a recessive lethal

Consider one diploid locus with alleles $D$ and $d$ in an infinite population
with random union of gametes, discrete nonoverlapping generations, no mutation
and no drift. Homozygotes transmit their allele, and a $Dd$ heterozygote of
either sex transmits $D$ with probability $k \in [1/2, 1]$ and $d$ with
probability $1 - k$ ($k = 1/2$ is Mendelian segregation). Zygote viabilities
are $w_{DD} = 0$ and $w_{Dd} = w_{dd} = 1$, and every surviving individual
contributes equally to the next gamete pool.

Let $p \in [0, 1)$ be the frequency of $D$ among the gametes of one
generation. Random union gives zygote frequencies $p^2$, $2p(1-p)$ and
$(1-p)^2$ for $DD$, $Dd$ and $dd$, so the mean viability is
$\overline w(p) = 1 - p^2 > 0$, and the frequency of $D$ among the gametes of
the next generation is

$$F_k(p) = \frac{2kp(1-p)}{1-p^2} = \frac{2kp}{1+p}.$$

Then $0 \le F_k(p) < 1$, so the recursion $p_{t+1} = F_k(p_t)$ can be
iterated from every $p_0 \in [0, 1)$. At $p = 1$ every zygote is $DD$, no
individual survives and the recursion is not defined; the rational expression
$2kp/(1+p)$ is not used there.

**Theorem.**

1. For every $k \in [1/2, 1]$, $p = 0$ is a fixed point of $F_k$.
2. If $1/2 < k < 1$, then $p_* = 2k - 1$ lies in $(0, 1)$ and is a fixed
   point of $F_k$. It is locally asymptotically stable, and the mean
   viability there is $\overline w(p_*) = 1 - (2k-1)^2$.
3. If $k = 1/2$, then $p_t = p_0/(1 + t p_0)$ for every $p_0 \in [0, 1)$ and
   every integer $t \ge 0$; in particular $p_t \to 0$ as $t \to \infty$.

## Depends on

None.

## Proof depends on

None.

## Remarks

Other pages state these related results. Without viability differences, the
same transmission rule makes the frequency of $D$ increase strictly and tend
to $1$ for every $k > 1/2$ and every initial frequency strictly between zero
and one:
[Allele frequency change under meiotic drive without viability differences](../one-locus-selection-dynamics/meiotic-drive-without-viability-differences.md).
The [selfish genetic elements](selfish-genetic-elements-and-suppressors.md)
page places this model among other transmission-conflict models.

## Sources

- A. Deredec, A. Burt and H. C. J. Godfray, "The population genetics of using homing endonuclease genes in vector and pest management", *Genetics* 179 (2008), 2013–2026, <https://doi.org/10.1534/genetics.108.089037> (PMCID: PMC2516076), Theoretical Results, part on driving HEGs, case of a HEG active after gene expression. There a homing gene with homing rate $e$, homozygote cost $s$ and heterozygote cost $sh$, equal in the two sexes, follows recurrence (1); its heterozygote term $(1-sh)pq(1+e)$ means that heterozygotes transmit the gene with probability $(1+e)/2$, so $k = (1+e)/2$ and $e = 2k - 1$. The page specialises the source to $s = 1$ and $h = 0$. Then (1) is the recursion above and $q = 0$ solves it (clause 1). For $0 < e < 1$, the interior equilibrium (4) is $q^* = e$, and stability condition (5), with denominators cleared, reads $e < s(1 - h + eh)$ and $sh(1+e) < e$, that is $0 < e < 1$; the paragraph after Figure 1 states that for $s = 1$, $h = 0$ the equilibrium frequency is $e$ and the load $e^2$, and the denominator of (1), the mean fitness, is $1 - q^2$, so $1 - \overline w(p_*) = e^2$ (clause 2).
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Chapter II, equations (II-90)–(II-93), p. 77: the recessive-lethal recursion $p' = p/(1+p)$ under Mendelian segregation and its solution $p_t = p_0/(1 + p_0 t)$ (clause 3).
