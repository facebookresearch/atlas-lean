# Conditional recombinations for a two-leaf threading

For the [two-leaf DSMC posterior](two-leaf-dsmc-threading-weights.md) with $L>0$, fix a
coalescence path $z$ of positive [marginal weight](two-leaf-coalescence-hmm.md) $w(z)$.
Given this path and the observed columns, the marks at the $T$ boundaries are independent.
At boundary $t$ put $j=z_t$ and $b=z_{t+1}$. The normalizer is $A(j,b)>0$ and the mass of
mark $r$ is

$$
G_{j,b}(r)=\frac{H(j,r,b)}{A(j,b)}.
$$

In particular, the null mark has zero mass if $j\ne b$. When $j=b$, the alternatives to the
null mark include cuts on either branch followed by reattachment at the **same** root time.
A cut at index $k>\min(j,b)$ has zero mass. The formula retains the actual cut weights, which
vanish for $\rho=0$.

For every mark sequence $r$, including incompatible ones, the joint conditional mass is

$$
\frac{W(z,r)}{w(z)}=\prod_{t=0}^{T-1}G_{z_t,z_{t+1}}(r_t).
$$

This gives mass one to the empty sequence for $T=0$. It specifies no conditional law at a
zero-weight path.

## Depends on

- [Two-leaf threading weights in the discretized coalescent](two-leaf-dsmc-threading-weights.md)
- [Summing out recombinations gives the two-leaf threading HMM](two-leaf-coalescence-hmm.md)

## Proof depends on

None beyond the marginal factorization above.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, Figure 3 and p. 21, equations (24)–(25) and the two
  cut cases; [Text S1](https://journals.plos.org/plosgenetics/article/file?type=supplementary&id=info:doi/10.1371/journal.pgen.1004342.s022),
  p. 3, equations (S5)–(S6).
