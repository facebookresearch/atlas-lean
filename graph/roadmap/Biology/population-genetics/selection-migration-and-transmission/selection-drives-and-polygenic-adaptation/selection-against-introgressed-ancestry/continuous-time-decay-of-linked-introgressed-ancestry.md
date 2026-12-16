# Continuous-time decay of linked introgressed ancestry

A neutral introgressed allele $a$ sits $L$ base pairs from a deleterious allele with selection coefficient $s > 0$; the recombination rate is $r$ per base pair per generation. Let $f_a(0)$ be the initial frequency of $a$. When $rL>0$, the separation time $\tau$ is exponential with rate $rL$, so $P(\tau>t)=e^{-rLt}$ for every $t\ge0$. When $rL=0$, $\tau=\infty$ almost surely. At admixture the deleterious allele is fixed in the donor and absent from the recipient. While linked, the haplotype's frequency decays at rate $s$; once recombination moves $a$ onto a recipient background its frequency stays constant, so after $T \ge 0$ generations it is $f_a(0)\,e^{-s\min(\tau, T)}$.

**Formula.** For every $T \ge 0$, the expected frequency after $T$ generations is

$$f_a(T) = f_a(0)\left(e^{-rLT}e^{-sT} + \int_0^T rL\,e^{-rLt}e^{-st}\,dt\right) = f_a(0)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}.$$

As $T\to\infty$, $f_a(T) \to f_a(0)\,\frac{rL}{rL + s}$. For $rL = 0$ these give $f_a(T) = f_a(0)\,e^{-sT}$ and the limit $0$.

**Segregating deleterious allele.** Write $f_N$ and $f_H$ for the donor and recipient frequencies before admixture. Treat them as real parameters in the linear model below. The model's value after $T\ge0$ generations is

$$f_a(0)(1 - f_N + f_H) + (f_N - f_H)\,f_a(0)\,e^{-s\min(\tau, T)}.$$

Taking its expectation gives

$$f_a(T) = f_a(0)\left(1 - f_N + f_H + (f_N - f_H)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}\right).$$

This expected value represents a frequency only if it lies in $[0,1]$. When $0\le f_H\le f_N\le1$ and $0\le f_a(0)\le1$, it lies between $f_a(0)(1-f_N+f_H)$ and $f_a(0)$. If $f_H>f_N$, it can exceed $1$.

## Proof sketch

The first term is the contribution from $\tau>T$. The integral averages the survival factor $e^{-st}$ over separations at times $0\le t\le T$, with density $rLe^{-rLt}$ for $rL>0$. If $rL=0$, there is no integral contribution. The segregating-allele formula follows by linearity of expectation. For the bounds, write $g = (rL + s\,e^{-T(rL+s)})/(rL+s)$, which lies in $(0, 1]$ for $T \ge 0$ and $rL \ge 0$; the expected value is then $f_a(0)\bigl(1 - (f_N - f_H)(1 - g)\bigr)$, which lies between $f_a(0)(1 - f_N + f_H)$ and $f_a(0)$ when $0 \le f_N - f_H \le 1$ and $f_a(0) \ge 0$. With $f_a(0) = 0.9$, $f_H = 1$, $f_N = 0$, $rL = 0$ and $sT = 1$ it is $0.9\,(2 - e^{-1}) > 1$.

## Sources

- K. Harris and R. Nielsen, "The genetic cost of Neanderthal introgression", Genetics 203 (2016), 881–891, section "Depletion of Neanderthal Ancestry Near Genes Can Be Explained Without Reproductive Incompatibilities", Equations 1–2, the paragraph after them and the display that follows it, <https://doi.org/10.1534/genetics.116.186890> (PMC4896200).
