# Continuous-time decay of linked introgressed ancestry

A neutral introgressed allele $a$ sits $L$ base pairs from a deleterious allele with selection coefficient $s > 0$; the recombination rate is $r$ per base pair per generation. The initial frequency $f_a(0)$ of $a$ is an arbitrary real parameter. The separation time $\tau$ is a measurable random time with values in $[0,\infty]$ on a probability space, with $P(\tau>t)=e^{-rLt}$ for every $t\ge0$: when $rL>0$ it is exponential with rate $rL$, and when $rL=0$, $\tau=\infty$ almost surely. At admixture the deleterious allele is fixed in the donor and absent from the recipient. While linked, the haplotype's frequency decays at rate $s$; once recombination moves $a$ onto a recipient background its frequency stays constant, so after $T \ge 0$ generations it is $f_a(0)\,e^{-s\min(\tau, T)}$.

**Formula.** For every $T \ge 0$, the expected frequency after $T$ generations is

$$f_a(T) = f_a(0)\left(e^{-rLT}e^{-sT} + \int_0^T rL\,e^{-rLt}e^{-st}\,dt\right) = f_a(0)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}.$$

As $T\to\infty$, $f_a(T) \to f_a(0)\,\frac{rL}{rL + s}$. For $rL = 0$ these give $f_a(T) = f_a(0)\,e^{-sT}$ and the limit $0$.

**Segregating deleterious allele.** Write $f_N$ and $f_H$ for the donor and recipient frequencies before admixture. Treat them as real parameters in the linear model below. The model's value after $T\ge0$ generations is

$$f_a(0)(1 - f_N + f_H) + (f_N - f_H)\,f_a(0)\,e^{-s\min(\tau, T)}.$$

Taking its expectation gives

$$f_a(T) = f_a(0)\left(1 - f_N + f_H + (f_N - f_H)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}\right).$$

## Sources

- K. Harris and R. Nielsen, "The genetic cost of Neanderthal introgression", Genetics 203 (2016), 881–891, section *Depletion of Neanderthal Ancestry Near Genes Can Be Explained Without Reproductive Incompatibilities*, Equations 1–2, the paragraph after them and the display that follows it, <https://doi.org/10.1534/genetics.116.186890> (PMC4896200).
