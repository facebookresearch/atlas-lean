# Sexual selection through mate choice

The [normalized preference-kernel model](female-choice-with-a-normalized-preference-kerne.md)
gives the joint parent-type law and both parental contributions, with
neutral preferences, a common preference kernel and pair-specific fertility
as explicit cases. It does not identify the selected fathers' trait
frequencies with offspring trait frequencies without a transmission rule.
The [linear preference–trait model](runaway-criterion-in-a-linear-model-of-female-pr.md)
is a separate model for changes in two quantitative means.

Consider a haploid population with two loci and finite nonempty allele
sets $K$ for female preference and $I$ for male trait. In a deterministic
generation, both sexes start with the same haplotype frequencies $x_{ki}\ge 0$
summing to one. Write

$$p_k=\sum_i x_{ki},\qquad q_i=\sum_k x_{ki},\qquad D_{ki}=x_{ki}-p_kq_i.$$

Viability selection weights females by $u_k\ge 0$ and males by $v_i\ge 0$,
with $\sum_k p_k u_k>0$ and $\sum_i q_i v_i>0$. Each surviving female of
preference $k$ mates once, choosing male haplotype $(\ell,i)$ with
probability $x_{\ell i} v_i \psi_k(i)/Z_k$ for preference weights
$\psi_k(i)>0$. Choices are independent, with no limit on male mating
capacity. Weight the resulting matings by their expected fertility
$F_{ki}\ge 0$. Here

$$Z_k=\sum_j q_j v_j\psi_k(j),\qquad
H_{ki}=\frac{u_k v_i\psi_k(i) F_{ki}}{Z_k}.$$

Assume $\bar H=\sum_{k,i}p_k q_i H_{ki}>0$. Define the relative pair
weight and its two averages by

$$W_{ki}=H_{ki}/\bar H,\qquad A_k=\sum_i q_i W_{ki},\qquad
B_i=\sum_k p_k W_{ki}.$$

For each pair, an offspring copies the preference allele of a uniformly
chosen parent. Given this choice, it copies the trait allele of the other
parent with probability $\rho\in[0,1/2]$ and of the same parent otherwise.
There is no mutation or further selection. Offspring sex is independent
of haplotype. Write primes for frequencies and linkage disequilibria in
the offspring before viability selection.

Then $x'$ is a probability vector given by

$$2x'_{ki}=(1-\rho)x_{ki}(A_k+B_i)
 +\rho\left(p_k q_i W_{ki}+\sum_{\ell,j}x_{\ell i}x_{kj}W_{\ell j}\right).$$

The one-generation allele frequency changes are independent of $\rho$ at
fixed $x$:

$$\begin{aligned}
2(p'_k-p_k)&=p_k(A_k-1)+\sum_i D_{ki}(B_i-1),\\
2(q'_i-q_i)&=q_i(B_i-1)+\sum_k D_{ki}(A_k-1).
\end{aligned}$$

For constant positive female viability and constant positive fertility,
$A_k=1$ for every $k$: preference changes only through association with
the trait. If also $D_{ki}=0$ for all $k,i$, then $p'=p$ but

$$2D'_{ki}=\rho p_k q_i(W_{ki}-B_i).$$

In this case, for $\rho>0$, some $D'_{ki}$ is nonzero exactly when two
preferences of positive frequency give different distributions of the
chosen father's trait.

## Depends on

- [Haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [First-locus frequencies](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-fst-2.md)
- [Second-locus frequencies](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-snd-2.md)
- [Pairwise linkage disequilibria](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-2.md)

## Proof depends on

- [Female choice, parental contributions and mating fertility](female-choice-with-a-normalized-preference-kerne.md)
- [Disequilibria sum to zero over the first locus](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-fst.md)
- [Disequilibria sum to zero over the second locus](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-snd.md)

## Expansion

Lande's abstract concerns polygenic preferences, stabilizing male selection,
initial conditions and drift along equilibrium lines; reproducing that
model requires its full equations, not just the kernel specialization.

## Sources

- R. Lande, "Models of speciation by sexual selection on polygenic traits", PNAS 78 (1981), 3721--3725, <https://doi.org/10.1073/pnas.78.6.3721>, abstract.
- The [parental kernel](female-choice-with-a-normalized-preference-kerne.md) supplies the choice and fertility conventions and the [two-locus meiosis model](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/two-locus-viability-selection-with-recombination.md) the parental switching convention. The haploid recurrence, allele frequency changes and disequilibrium criterion are derived here, not claims about Lande's polygenic model.
